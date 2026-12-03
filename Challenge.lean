module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathoverflow148467

universe u

def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

def IsRTree (X : Type*) [MetricSpace X] : Prop :=
  IsCAT0 X ∧ ∀ w x y z : X,
    dist w x + dist y z ≤ max (dist w y + dist x z) (dist w z + dist x y)

def HasHilbertLog (X : Type u) [MetricSpace X] : Prop :=
  ∀ b : X, ∃ (H : Type u) (ng : NormedAddCommGroup H)
    (ip : @InnerProductSpace ℝ H _ ng.toSeminormedAddCommGroup) (L : X → H),
      (∀ x : X, ng.norm (L x) = dist x b) ∧
      (∀ x y : X, ng.norm (@Sub.sub H ng.toSub (L x) (L y)) ≤ dist x y) ∧
      (∀ w : H, ∃ c : ℝ → X, c 0 = b ∧ ∀ x : X,
        HasDerivAt (fun t : ℝ => dist x (c t) ^ 2) (-2 * @inner ℝ H ip.toInner (L x) w) 0)

def IsBarycenter {X ι : Type*} [MetricSpace X] [Fintype ι] (g : ι → X) (p : X) : Prop :=
  ∀ q : X, ∑ i : ι, dist (g i) p ^ 2 ≤ ∑ i : ι, dist (g i) q ^ 2

noncomputable def barycenter {X ι : Type*} [MetricSpace X] [Nonempty X] [Fintype ι]
    (g : ι → X) : X :=
  @dite X (∃ p : X,IsBarycenter g p) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => Classical.arbitrary X)

noncomputable def familyVariance {X ι : Type*} [MetricSpace X] [Nonempty X] [Fintype ι]
    (g : ι → X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (g i) (barycenter g) ^ 2

abbrev Cube (n : ℕ) : Type := Fin n → Bool

def walshChar {n : ℕ} (A : Finset (Fin n)) (x : Cube n) : ℤ :=
  ∏ i ∈ A, if x i then (-1 : ℤ) else 1

def posHalf {n : ℕ} (A : Finset (Fin n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walshChar A x = 1)

def negHalf {n : ℕ} (A : Finset (Fin n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walshChar A x = -1)

def flipCoord {n : ℕ} (x : Cube n) (j : Fin n) : Cube n :=
  Function.update x j (!x j)

noncomputable def subsetBarycenter {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) (S : Finset (Cube n)) : X :=
  barycenter (fun x : {y : Cube n // y ∈ S} => f x.1)

noncomputable def imageBarycenter {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X] [DecidableEq X]
    (f : Cube n → X) (S : Finset (Cube n)) : X :=
  barycenter (fun z : {w : X // w ∈ S.image f} => z.1)

noncomputable def walshCoeffSq {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) (A : Finset (Fin n)) : ℝ :=
  (1/4 : ℝ) * dist (subsetBarycenter f (posHalf A)) (subsetBarycenter f (negHalf A)) ^ 2

noncomputable def cubeVariance {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (barycenter f) ^ 2

noncomputable def walshEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty), walshCoeffSq f A

noncomputable def halfCubeEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  (1/2 : ℝ) * ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    (dist (subsetBarycenter f (posHalf A)) (barycenter f) ^ 2 +
     dist (subsetBarycenter f (negHalf A)) (barycenter f) ^ 2)

noncomputable def posHalfCubeEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    dist (subsetBarycenter f (posHalf A)) (barycenter f) ^ 2

noncomputable def laplacianWalshEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    (A.card : ℝ) ^ 2 * walshCoeffSq f A

noncomputable def laplacianEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * (n : ℝ) ^ 2 *
    ∑ x : Cube n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2

noncomputable def dirichletEnergy {n : ℕ} {X : Type*} [MetricSpace X] (f : Cube n → X) : ℝ :=
  ∑ j : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (f (flipCoord x j)) ^ 2

def balancedHalfSets (n : ℕ) : Finset (Finset (Cube n)) :=
  Finset.univ.filter (fun S : Finset (Cube n) => S.card = 2 ^ (n - 1))

noncomputable def randomHalfSetEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  (1/4 : ℝ) * ((2 : ℝ) ^ n - 1) * ((balancedHalfSets n).card : ℝ)⁻¹ *
    ∑ S ∈ balancedHalfSets n, dist (subsetBarycenter f S) (subsetBarycenter f Sᶜ) ^ 2

noncomputable def randomHalfSetCenterEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n - 1) * ((balancedHalfSets n).card : ℝ)⁻¹ *
    ∑ S ∈ balancedHalfSets n, dist (subsetBarycenter f S) (barycenter f) ^ 2

open Finset Real Sum

theorem hilbert_parseval_and_laplacian {n : ℕ} (hn : 1 ≤ n) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Cube n → E) :
    walshEnergy f = cubeVariance f ∧
    halfCubeEnergy f = cubeVariance f ∧
    posHalfCubeEnergy f = cubeVariance f ∧
    laplacianWalshEnergy f = (1/4:ℝ) * laplacianEnergy f := by
  sorry

theorem normed_bessel_dim_two_iff_inner (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (IsCAT0 E ↔ ∃ _ : InnerProductSpace ℝ E,True) ∧
    (StrictConvex ℝ (Metric.closedBall (0 : E) 1) →
      ((∀ f : Cube 2 → E,walshEnergy f ≤ cubeVariance f) ↔
        ∃ _ : InnerProductSpace ℝ E, True)) := by
  sorry

theorem cat0_dim_one_identities (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hX : IsCAT0 X) (f : Cube 1 → X) :
    walshEnergy f = cubeVariance f ∧
    halfCubeEnergy f = cubeVariance f ∧
    laplacianWalshEnergy f = (1/4:ℝ) * laplacianEnergy f := by
  sorry

theorem cat0_dim_two_sharp_bessel (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hX : IsCAT0 X) (f : Cube 2 → X) :
    walshEnergy f ≤ halfCubeEnergy f ∧
    halfCubeEnergy f ≤ cubeVariance f ∧
    laplacianWalshEnergy f ≤ (1/4:ℝ) * laplacianEnergy f := by
  sorry

theorem leaveOneOut_variance_ge {M : ℕ} (hM : 2 ≤ M) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (g : Fin M → X) :
    ((M : ℝ) * ((M : ℝ) - 2)/((M : ℝ) - 1) ^ 2) * familyVariance g ≤ (M : ℝ)⁻¹ * ∑ k : Fin M,
        familyVariance (fun i : {j : Fin M // j ≠ k} => g i.1) := by
  sorry

theorem cat0_random_halfSet_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    randomHalfSetEnergy f ≤ randomHalfSetCenterEnergy f ∧
    randomHalfSetCenterEnergy f ≤ cubeVariance f := by
  sorry

theorem cat0_harmonic_iff_const {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    (laplacianEnergy f = 0 ↔ ∃ c : X,∀ x : Cube n,f x = c) ∧
    (cubeVariance f = 0 ↔ ∃ c : X,∀ x : Cube n,f x = c) := by
  sorry

theorem cat0_laplacian_poincare {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    cubeVariance f ≤ (1/4 : ℝ) * dirichletEnergy f ∧
    cubeVariance f ≤ laplacianEnergy f ∧
    dirichletEnergy f ≤ 4 * laplacianEnergy f ∧
    laplacianEnergy f ≤ (n : ℝ) * dirichletEnergy f := by
  sorry

theorem cat0_levelOne_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    (∀ (A : Finset (Fin n)) (j : Fin n), j ∈ A → walshCoeffSq f A ≤
        (1/4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (f (flipCoord x j)) ^ 2) ∧
    (∑ j : Fin n,walshCoeffSq f {j}) ≤ (1/4 : ℝ) * dirichletEnergy f ∧
    (∑ j : Fin n,walshCoeffSq f {j}) ≤ laplacianEnergy f := by
  sorry

theorem hilbertLog_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (hX : IsCAT0 X) (hL : HasHilbertLog X) (f : Cube n → X) :
    walshEnergy f ≤ halfCubeEnergy f ∧
    halfCubeEnergy f ≤ cubeVariance f ∧
    posHalfCubeEnergy f ≤ cubeVariance f ∧
    laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * cubeVariance f ∧
    laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * laplacianEnergy f := by
  sorry

def HyperbolicSpace (m : ℕ) : Type :=
  {x : Fin (m+1) → ℝ // x 0^2 - (∑ i : Fin m,x i.succ^2)=1 ∧ 0 < x 0}

noncomputable def hyperbolicDist {m : ℕ} (x y : HyperbolicSpace m) : ℝ :=
  Real.log ((x.1 0 * y.1 0 - ∑ i : Fin m, x.1 i.succ * y.1 i.succ) +
    Real.sqrt ((x.1 0 * y.1 0 - ∑ i : Fin m, x.1 i.succ * y.1 i.succ) ^ 2 - 1))

theorem hyperbolicSpace_metric_axioms (m : ℕ) :
    (∀ x : HyperbolicSpace m, hyperbolicDist x x = 0) ∧
    (∀ x y : HyperbolicSpace m, hyperbolicDist x y = hyperbolicDist y x) ∧
    (∀ x y z : HyperbolicSpace m,
      hyperbolicDist x z ≤ hyperbolicDist x y + hyperbolicDist y z) ∧
    (∀ {x y : HyperbolicSpace m}, hyperbolicDist x y = 0 → x = y) := by
  sorry

noncomputable instance instMetricSpaceHyperbolicSpace (m : ℕ) :
    MetricSpace (HyperbolicSpace m) where
  dist := hyperbolicDist
  dist_self := (hyperbolicSpace_metric_axioms m).1
  dist_comm := (hyperbolicSpace_metric_axioms m).2.1
  dist_triangle := (hyperbolicSpace_metric_axioms m).2.2.1
  eq_of_dist_eq_zero := (hyperbolicSpace_metric_axioms m).2.2.2

theorem hyperbolicSpace_nonempty (m : ℕ) : Nonempty (HyperbolicSpace m) := by
  sorry

instance instNonemptyHyperbolicSpace (m : ℕ) : Nonempty (HyperbolicSpace m) :=
  hyperbolicSpace_nonempty m

theorem hyperbolicSpace_completeSpace (m : ℕ) : CompleteSpace (HyperbolicSpace m) := by
  sorry

instance instCompleteSpaceHyperbolicSpace (m : ℕ) : CompleteSpace (HyperbolicSpace m) :=
  hyperbolicSpace_completeSpace m

theorem hyperbolicSpace_bessel (m : ℕ) :
    IsCAT0 (HyperbolicSpace m) ∧
    HasHilbertLog (HyperbolicSpace m) ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ f : Cube n → HyperbolicSpace m, walshEnergy f ≤ halfCubeEnergy f ∧
      halfCubeEnergy f ≤ cubeVariance f ∧
      posHalfCubeEnergy f ≤ cubeVariance f ∧
      laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * cubeVariance f ∧
      laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * laplacianEnergy f := by
  sorry

theorem rtree_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (hT : IsRTree X) (f : Cube n → X) :
    walshEnergy f ≤ (5/2 : ℝ) * cubeVariance f ∧
    halfCubeEnergy f ≤ (3 + 2 * Real.sqrt 2) * cubeVariance f ∧
    laplacianWalshEnergy f ≤ (5/2 : ℝ) * (n : ℝ) ^ 2 * cubeVariance f ∧
    laplacianWalshEnergy f ≤ (5/2:ℝ) * (n : ℝ) ^ 2 * laplacianEnergy f := by
  sorry

def L2Prod (X Y : Type*) : Type _ := X × Y

noncomputable def l2ProdDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p q : L2Prod X Y) : ℝ :=
  Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)

theorem l2Prod_metric_axioms (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (∀ p : L2Prod X Y, l2ProdDist p p = 0) ∧
    (∀ p q : L2Prod X Y, l2ProdDist p q = l2ProdDist q p) ∧
    (∀ p q r : L2Prod X Y, l2ProdDist p r ≤ l2ProdDist p q + l2ProdDist q r) ∧
    (∀ {p q : L2Prod X Y}, l2ProdDist p q = 0 → p = q) := by
  sorry

noncomputable instance instMetricSpaceL2Prod (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    MetricSpace (L2Prod X Y) where
  dist := l2ProdDist
  dist_self := (l2Prod_metric_axioms X Y).1
  dist_comm := (l2Prod_metric_axioms X Y).2.1
  dist_triangle := (l2Prod_metric_axioms X Y).2.2.1
  eq_of_dist_eq_zero := (l2Prod_metric_axioms X Y).2.2.2

instance instNonemptyL2Prod (X Y : Type*) [Nonempty X] [Nonempty Y] :
    Nonempty (L2Prod X Y) :=
  ⟨(Classical.arbitrary X,Classical.arbitrary Y)⟩

theorem l2Prod_completeSpace (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (L2Prod X Y) := by
  sorry

instance instCompleteSpaceL2Prod (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (L2Prod X Y) :=
  l2Prod_completeSpace X Y

theorem l2Prod_cat0_and_bessel (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] [Nonempty X] [Nonempty Y]
    (hX : IsCAT0 X) (hY : IsCAT0 Y) :
    IsCAT0 (L2Prod X Y) ∧
    (∀ {n : ℕ} (f : Cube n → L2Prod X Y),
      cubeVariance f = cubeVariance (fun x => (f x).1) + cubeVariance (fun x => (f x).2) ∧
      walshEnergy f = walshEnergy (fun x => (f x).1) + walshEnergy (fun x => (f x).2) ∧
      halfCubeEnergy f = halfCubeEnergy (fun x => (f x).1) + halfCubeEnergy (fun x => (f x).2) ∧
      posHalfCubeEnergy f =
        posHalfCubeEnergy (fun x => (f x).1) + posHalfCubeEnergy (fun x => (f x).2) ∧
      laplacianWalshEnergy f =
        laplacianWalshEnergy (fun x => (f x).1) + laplacianWalshEnergy (fun x => (f x).2) ∧
      laplacianEnergy f = laplacianEnergy (fun x => (f x).1) + laplacianEnergy (fun x => (f x).2)) ∧
    (IsRTree X → HasHilbertLog Y → ∀ {n : ℕ}, 1 ≤ n → ∀ f : Cube n → L2Prod X Y,
      walshEnergy f ≤ (5/2 : ℝ) * cubeVariance f ∧
      halfCubeEnergy f ≤ (3 + 2 * Real.sqrt 2) * cubeVariance f ∧
      laplacianWalshEnergy f ≤ (5/2 : ℝ) * (n : ℝ) ^ 2 * cubeVariance f ∧
      laplacianWalshEnergy f ≤ (5/2:ℝ) * (n : ℝ) ^ 2 * laplacianEnergy f) := by
  sorry

def StarTree (ι : Type*) : Type _ :=
  {p : Option ι × ℝ // (p.1=none → p.2=0) ∧ (p.1 ≠ none → 0 < p.2)}

noncomputable def starTreeDist {ι : Type*} (p q : StarTree ι) : ℝ :=
  @ite ℝ (p.1.1 = q.1.1) (Classical.propDecidable _) |p.1.2 - q.1.2| (p.1.2 + q.1.2)

theorem starTree_metric_axioms (ι : Type*) :
    (∀ p : StarTree ι, starTreeDist p p = 0) ∧
    (∀ p q : StarTree ι, starTreeDist p q = starTreeDist q p) ∧
    (∀ p q r : StarTree ι, starTreeDist p r ≤ starTreeDist p q + starTreeDist q r) ∧
    (∀ {p q : StarTree ι}, starTreeDist p q = 0 → p = q) := by
  sorry

noncomputable instance instMetricSpaceStarTree (ι : Type*) : MetricSpace (StarTree ι) where
  dist := starTreeDist
  dist_self := (starTree_metric_axioms ι).1
  dist_comm := (starTree_metric_axioms ι).2.1
  dist_triangle := (starTree_metric_axioms ι).2.2.1
  eq_of_dist_eq_zero := (starTree_metric_axioms ι).2.2.2

instance instNonemptyStarTree (ι : Type*) : Nonempty (StarTree ι) :=
  ⟨⟨(none, 0), fun _ => rfl, fun h => False.elim (h rfl)⟩⟩

theorem starTree_completeSpace (ι : Type*) : CompleteSpace (StarTree ι) := by
  sorry

instance instCompleteSpaceStarTree (ι : Type*) : CompleteSpace (StarTree ι) :=
  starTree_completeSpace ι

theorem starTree_isRTree (ι : Type*) : IsRTree (StarTree ι) := by
  sorry

theorem starTree_four_spectral_collapse {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Cube n → StarTree (Fin 4), cubeVariance f = 1 ∧
      laplacianEnergy f = (2 * (n : ℝ) - 2) ^ 2 ∧
      (n : ℝ) ^ 2 ≤ laplacianEnergy f ∧
      (∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A = 0) ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      posHalfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0 := by
  sorry

theorem injective_spectral_collapse :
    (∀ {n : ℕ}, 2 ≤ n → ∃ f : Cube n → StarTree (Cube n), Function.Injective f ∧
      (∀ [DecidableEq (StarTree (Cube n))] (S : Finset (Cube n)), S.Nonempty →
        imageBarycenter f S = subsetBarycenter f S) ∧
      cubeVariance f = 1 ∧
      laplacianEnergy f = (n : ℝ) ^ 2 ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0) ∧
    (∀ {n : ℕ}, 6 ≤ n → ∃ f : Cube n → StarTree (Fin 3), Function.Injective f ∧
      (∀ [DecidableEq (StarTree (Fin 3))] (S : Finset (Cube n)), S.Nonempty →
        imageBarycenter f S = subsetBarycenter f S) ∧
      1 ≤ cubeVariance f ∧
      0 < laplacianEnergy f ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      posHalfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0) := by
  sorry

theorem tripod_spectral_collapse_threshold :
    (∀ {n : ℕ}, 1 ≤ n → n ≤ 3 → ∀ f : Cube n → StarTree (Fin 3),
      (walshEnergy f = 0 ↔ ∃ c : StarTree (Fin 3), ∀ x : Cube n, f x = c) ∧
      (laplacianWalshEnergy f = 0 ↔ ∃ c : StarTree (Fin 3), ∀ x : Cube n, f x = c)) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∃ f : Cube n → StarTree (Fin 3), cubeVariance f = 1 ∧
      0 < laplacianEnergy f ∧
      (∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A = 0) ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      posHalfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0) := by
  sorry

theorem tripod_laplacian_dim_three_exceeds :
    ∃ f : Cube 3 → StarTree (Fin 3), cubeVariance f = 3/2 ∧ walshEnergy f = 3/2 ∧
      laplacianEnergy f = 21 ∧
      laplacianWalshEnergy f = 49/8 ∧
      (1/4:ℝ) * laplacianEnergy f < laplacianWalshEnergy f := by
  sorry

theorem tripod_laplacian_sqrt_blowup :
    (∀ {n : ℕ}, 3 ≤ n → ∃ f : Cube n → StarTree (Fin 3), 0 < laplacianEnergy f ∧
      (1/4 : ℝ) * laplacianEnergy f < laplacianWalshEnergy f ∧
      (1/384 : ℝ) * Real.sqrt (n : ℝ) * laplacianEnergy f ≤ laplacianWalshEnergy f) ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ f : Cube n → StarTree (Fin 3),
      0 < laplacianEnergy f ∧ C * laplacianEnergy f < laplacianWalshEnergy f) := by
  sorry

def HeawoodCone : Type :=
  {p : Option ((Bool × {u : Cube 3 // u ≠ fun _ => false}) ⊕
      {e : {u : Cube 3 // u ≠ fun _ => false} × {u : Cube 3 // u ≠ fun _ => false} × ℝ //
        Bool.xor (Bool.xor (e.1.1 0 && e.2.1.1 0) (e.1.1 1 && e.2.1.1 1))
          (e.1.1 2 && e.2.1.1 2) = false ∧
        0 < e.2.2 ∧ e.2.2 < Real.pi/3}) × ℝ //
    (p.1 = none → p.2 = 0) ∧ (p.1 ≠ none → 0 < p.2)}

noncomputable def heawoodConeDist (p q : HeawoodCone) : ℝ :=
  match p.1.1, q.1.1 with
    | none, _ => q.1.2
    | _, none => p.1.2
    | some ξ, some η =>
        let g : (Bool × {u : Cube 3 // u ≠ fun _ => false}) →
            (Bool × {u : Cube 3 // u ≠ fun _ => false}) → ℕ:=fun v₁ v₂ =>
          if v₁ = v₂ then 0 else if v₁.1 = v₂.1 then 2
          else if !Bool.xor (Bool.xor (v₁.2.1 0 && v₂.2.1 0) (v₁.2.1 1 && v₂.2.1 1))
            (v₁.2.1 2 && v₂.2.1 2) then 1 else 3
        let pv:=fun (e : {e : {u : Cube 3 // u ≠ fun _ => false} ×
              {u : Cube 3 // u ≠ fun _ => false} × ℝ //
              Bool.xor (Bool.xor (e.1.1 0 && e.2.1.1 0) (e.1.1 1 && e.2.1.1 1))
                (e.1.1 2 && e.2.1.1 2) = false ∧ 0 < e.2.2 ∧ e.2.2 < Real.pi/3}) v =>
          min (e.1.2.2 + (g (false,e.1.1) v : ℝ) * (Real.pi/3))
            (Real.pi/3 - e.1.2.2 + (g (true,e.1.2.1) v : ℝ) * (Real.pi/3))
        let θ : ℝ:=match ξ, η with
          | Sum.inl v₁, Sum.inl v₂ => (g v₁ v₂ : ℝ) * (Real.pi/3)
          | Sum.inl v, Sum.inr e => pv e v
          | Sum.inr e, Sum.inl v => pv e v
          | Sum.inr e₁, Sum.inr e₂ =>
              if e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1 then |e₁.1.2.2 - e₂.1.2.2|
              else min (e₂.1.2.2 + pv e₁ (false,e₂.1.1))
                (Real.pi/3 - e₂.1.2.2 + pv e₁ (true,e₂.1.2.1))
        Real.sqrt (p.1.2 ^ 2 + q.1.2 ^ 2 - 2 * p.1.2 * q.1.2 * Real.cos θ)

theorem heawoodCone_metric_axioms :
    (∀ p : HeawoodCone, heawoodConeDist p p = 0) ∧
    (∀ p q : HeawoodCone, heawoodConeDist p q = heawoodConeDist q p) ∧
    (∀ p q z : HeawoodCone,
      heawoodConeDist p z ≤ heawoodConeDist p q + heawoodConeDist q z) ∧
    (∀ {p q : HeawoodCone}, heawoodConeDist p q = 0 → p = q) := by
  sorry

noncomputable instance instMetricSpaceHeawoodCone : MetricSpace HeawoodCone where
  dist := heawoodConeDist
  dist_self := heawoodCone_metric_axioms.1
  dist_comm := heawoodCone_metric_axioms.2.1
  dist_triangle := heawoodCone_metric_axioms.2.2.1
  eq_of_dist_eq_zero := heawoodCone_metric_axioms.2.2.2

instance instNonemptyHeawoodCone : Nonempty HeawoodCone :=
  ⟨⟨(none, 0), fun _ => rfl, fun h => absurd rfl h⟩⟩

theorem heawoodCone_completeSpace : CompleteSpace HeawoodCone := by
  sorry

instance instCompleteSpaceHeawoodCone : CompleteSpace HeawoodCone := heawoodCone_completeSpace

theorem heawoodCone_isCAT0 : IsCAT0 HeawoodCone := by
  sorry

theorem heawoodCone_posHalf_exceeds {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : Cube n → HeawoodCone, cubeVariance f = 7/8 ∧ posHalfCubeEnergy f = 63/64 ∧
      posHalfCubeEnergy f = (9/8) * cubeVariance f := by
  sorry

theorem heawoodCone_not_hasHilbertLog : ¬ HasHilbertLog HeawoodCone := by
  sorry

theorem mathoverflow_148467 :
    ¬ ((∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
          ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
            IsCAT0 X → ∀ f : Cube n → X, c * cubeVariance f ≤ walshEnergy f) ∨
       (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
          ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
            IsCAT0 X → ∀ f : Cube n → X, c * laplacianEnergy f ≤ laplacianWalshEnergy f) ∨
       (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
          ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
            IsCAT0 X → ∀ f : Cube n → X, laplacianWalshEnergy f ≤ C * laplacianEnergy f)) := by
  sorry

end Mathoverflow148467

end
