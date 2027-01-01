module
public import Resonant.Cluster.Resize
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

def Inside (R : Regime ι) (L : ℝ) {Y : Type} [NormedAddCommGroup Y] (v : ι → Y) :=
  ∀ᶠ i in R.l, ‖v i‖ ≤ 4 * R.h i ^ L

lemma Inside.cost {Y : Type} [NormedAddCommGroup Y] {v : ι → Y} (h : Inside R L v) :
    Cost R false v :=
  ⟨4,by norm_num,L,h.mono fun i hi => ⟨norm_nonneg _,hi⟩⟩

lemma Inside.real (h : Inside R L ξ₀) : Inside R L (fun i => realAmp (ξ₀ i)) := by
  simp only [Inside,norm_realAmp]
  exact h

lemma Driven.force_limit (C : Driven R τ P₀ δ d L) (hz : Inside R L ζ) :
    Tendsto (fun i => (R.h i ^ d)⁻¹ • (P₀ i (τ i)).liftC (ζ i)) R.l (𝓝 0) := by
  have hh := C.synth.norm.const_mul 4
  simp only [norm_zero,mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [hz,R.pos] with i hi hp
  change ‖rescaled R d P₀ τ i (ζ i)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le L)]
  refine ((rescaled R d P₀ τ i).le_opNorm _).trans ?_
  rw [← mul_assoc,mul_comm (4 * R.h i ^ L)]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

lemma Driven.approach (C : Driven R τ P₀ δ d L) (hz : Inside R L ζ) :
    Approach R τ P₀ (radius R d) ζ := by
  refine ⟨C.paths,Cost.power R d,inv_power R d,
    R.pos.mono fun _ hi => (Real.rpow_pos_of_pos hi _).ne',C.time,hz.cost,?_⟩
  have hd := (C.force_limit hz).sub (flat_zero ((C.paths.force 0).val.smul (inv_power R d)))
  rw [sub_zero] at hd
  simp only [source_eq,System.drive,smul_sub]
  exact C.kernel.prodMk_nhds hd

def disk (R : Regime ι) (L : ℝ) (k : ℕ) :=
  RankOne.across R (fun i => {ζ : ComplexAmp k | ‖ζ‖ ≤ 4 * R.h i ^ L})

lemma disk_fst (R : Regime ι) (L : ℝ) (k : ℕ) : Tendsto Prod.fst (disk R L k).l R.l :=
  RankOne.range_fst R _

lemma disk_at (R : Regime ι) (L : ℝ) (k : ℕ) : Inside (disk R L k) L Prod.snd :=
  RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hx => hx)

lemma Driven.disk_approach (C : Driven R τ P₀ δ d L) :
    Approach (disk R L k) (τ ∘ Prod.fst) (P₀ ∘ Prod.fst) (radius (disk R L k) d) Prod.snd :=
  (C.pull (disk_fst R L k) (fun _ => rfl)).approach (disk_at R L k)


end Corner.Cluster
