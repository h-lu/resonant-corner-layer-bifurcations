module
public import Resonant.SpinCenter.Local

@[expose] public noncomputable section
namespace Corner.SpinCenter
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open SpinZero (Hit)
open Centers (energy energy_eq)
open Away (Cost Rate)
variable {s x y r B A : ℝ} {f : Line} {W V : ι → ℝ}

def mid (L : Levels) (n m : ℕ) := fun t => meanLevel L t n m

structure Rising (f : Line) (h : ℝ) : Prop where
  cont : ContinuousOn f (band h)
  lower : ∀ x ∈ band h, ∀ y ∈ band h, x ≤ y → y-x ≤ f y-f x

lemma rising (hv : Calibrated v) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (H : Hit R L N J) :
    ∀ᶠ i in R.l, Rising (mid L (N i) (J i)) (R.h i) := by
  filter_upwards [fast hv ht hw H] with i hi
  refine ⟨((hi false).1.continuousOn.add (hi true).1.continuousOn).div_const _,?_⟩
  intro x hx y hy he
  have hl (σ : Bool) := ShapeGraph.lower_bound (show OrdConnected (band (R.h i)) from
    ordConnected_Icc) (hi σ).1 (hi σ).2 hx hy he
  unfold mid meanLevel
  linarith [hl false,hl true]

lemma Rising.exists (G : Rising f h) (hx : |f h| ≤ h^2) : ∃ t ∈ band h, f t = 0 := by
  have hh := inside h
  have hl := G.lower _ (left_mem_Icc.mpr (hh.1.trans hh.2)) _ hh hh.1
  have hr := G.lower _ hh _ (right_mem_Icc.mpr (hh.1.trans hh.2)) hh.2
  exact intermediate_value_Icc (hh.1.trans hh.2) G.cont
    (show (0:ℝ) ∈ Icc (f (h-h^2)) (f (h+h^2)) from by
      rw [abs_le] at hx; constructor <;> linarith)

lemma Rising.control (G : Rising f h) (ht : t ∈ band h) (he : f t = 0) :
    |t-h| ≤ |f h| := by
  rcases le_total t h with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith [G.lower _ ht _ (inside h) hl,le_abs_self (f h)]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [G.lower _ (inside h) _ ht hl,neg_le_abs (f h)]

structure Anchor (R : Regime ι) (L : Levels) (N J : ι → ℕ) (W : ι → ℝ) : Prop where
  center : ∀ᶠ i in R.l, CenterAt L (W i) (N i) (J i)
  local_mem : ∀ᶠ i in R.l, W i ∈ band (R.h i)
  flat : Cost R true (fun i => W i-R.h i)

lemma anchor (hv : Calibrated v) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (H : Hit R L N J) : ∃ W, Anchor R L N J W := by
  have he := rising hv ht hw H
  have hf (K : ℝ) : ∀ᶠ i in R.l, |mid L (N i) (J i) (R.h i)| ≤ R.h i ^ K := by
    filter_upwards [H.flat K] with i hi
    unfold mid meanLevel
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hi true),abs_le.mp (hi false)]
  have hr : ∀ᶠ i in R.l, ∃ t ∈ band (R.h i), mid L (N i) (J i) t = 0 := by
    filter_upwards [he,hf 2] with i hi hh
    exact hi.exists (by rwa [Real.rpow_two] at hh)
  let W (i : ι) := Classical.epsilon (fun t => t ∈ band (R.h i) ∧ mid L (N i) (J i) t = 0)
  refine ⟨W,?_,?_,?_⟩
  · filter_upwards [hr,H.high,all_high H] with i hi hh hg
    exact ⟨hg _ (Classical.epsilon_spec hi).1,hh.1,(Classical.epsilon_spec hi).2⟩
  · exact hr.mono fun i hi => (Classical.epsilon_spec hi).1
  intro K
  filter_upwards [hr,he,hf K] with i hi hg hh
  rw [Real.norm_eq_abs]
  exact (hg.control (Classical.epsilon_spec hi).1 (Classical.epsilon_spec hi).2).trans hh

end Corner.SpinCenter
