module
public import Resonant.Cluster.Drive
public import Resonant.Cluster.Cover
public import Resonant.RankOne.Radii
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}

def Admits (β : Weight B) (P : System B k) (r a : ℝ) (ζ : ComplexAmp k) :=
  P.Good r ζ ∧ 2 * ‖P.inv‖ * ‖P.wave r ζ‖ < 1 ∧
    Narrow β a ((field B).re (P.wave r ζ))

lemma scaled_norm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ι → Y} (ht : Tendsto (fun i => R.h i ^ d • u i) R.l (𝓝 0)) (hb : 0 < b) :
    ∀ᶠ i in R.l, R.h i ^ d * ‖u i‖ < b := by
  filter_upwards [RankOne.norm_small ht hb,R.pos] with i hi hp
  rwa [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hi

lemma Driven.small (C : Driven R τ P₀ δ d L) (hz : Inside R L ζ) :
    ∀ᶠ i in R.l, ‖(P₀ i (τ i)).wave (R.h i ^ d) (ζ i)‖ ≤ R.h i ^ d := by
  have ht := Quadratic.root_local.smooth.continuousAt.tendsto.comp (C.approach hz).lim
  rw [Quadratic.root_zero] at ht
  filter_upwards [R.pos,RankOne.norm_small (Y := XC B) ht zero_lt_one] with i hp hi
  rw [wave_eq,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hi.le

lemma Driven.admits (C : Driven R τ P₀ δ d L) (hz : Inside R L ζ) (β : Weight B) :
    ∀ᶠ i in R.l, Admits β (P₀ i (τ i)) (R.h i ^ d) (δ i) (ζ i) := by
  have h₁ := scaled_norm (Y := Op B) (R := R) (d := d) C.inverse (by norm_num : (0:ℝ) < 1/2)
  have h₂ := (C.margin.const_mul (4 * ‖β.square‖)).eventually
    (Iic_mem_nhds (show 4 * ‖β.square‖ * 0 < 1 by simp))
  filter_upwards [C.gap,R.pos,h₁,h₂,C.small hz,(C.approach hz).good] with i hg hp ha hb hs hv
  change 4 * ‖β.square‖ * (R.h i ^ d * (δ i)⁻¹) ≤ 1 at hb
  rw [← mul_assoc,mul_inv_le_iff₀ hg,one_mul] at hb
  refine ⟨hv,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ‖(P₀ i (τ i)).inv‖)).trans_lt
      (by linarith only [ha])
  · unfold Narrow
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_re _).trans hs) (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    linarith only [hb]

lemma Driven.uniform (C : Driven R τ P₀ δ d L) (β : Weight B) :
    ∀ᶠ i in R.l, ∀ ζ, ‖ζ‖ ≤ 4 * R.h i ^ L →
      Admits β (P₀ i (τ i)) (R.h i ^ d) (δ i) ζ :=
  RankOne.over_iff.mp ((C.pull (disk_fst R L k) (fun _ => rfl)).admits (disk_at R L k) β)


end Corner.Cluster
