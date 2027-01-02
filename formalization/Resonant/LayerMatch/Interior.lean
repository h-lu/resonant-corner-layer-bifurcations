module
public import Resonant.LayerMatch.Uniform
public import Resonant.Zoom.Converse

@[expose] public noncomputable section
namespace Corner.LayerMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}

lemma strict (G : Source ν₀ Y₀ L₁ ψ β U P₃) (ho : Orders M' θ) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, Solves B.d h u →
      SupLE B.d (u - U h) (h ^ (1 + m₀ M' θ)) →
        Layer B.d B.d.surface A M' θ h u ∧ InteriorBounds B.d A M' θ h u := by
  have V := G.assembly
  obtain ⟨C,hC,hq⟩ := Zoom.outside_gap B.ok
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hp := Zoom.m_pos ho
  have h₀ := (Zoom.small_power hh (show 0 < 1 + m₀ M' θ by positivity)).eventually
    (Iio_mem_nhds (show 0 < C/4 by positivity))
  have he := Zoom.converse_single B.ok G.hv V.label V.reference ho
  obtain ⟨A₀,hA⟩ := he.exists
  filter_upwards [he,eventually_gt_atTop A₀] with A ha hb
  filter_upwards [ha,hA,h₀,Zoom.ref_approaches B.ok V.reference (show 0 < C/4 by positivity),
    eventually_mem_nhdsWithin] with h hr ht hs hv hh u hu hw
  have h' : 0 < h := hh
  refine ⟨hr u hu hw,?_,?_⟩
  · intro y hy r hq j hj
    exact ((ht u hu hw).2.1.2.2.2.1 y hy r hq j hj).trans_lt
      (mul_lt_mul_of_pos_right hb (Real.rpow_pos_of_pos h' _))
  · intro x hx
    have hl : |u x - U h x| < C/4 := (hw x hx.1).trans_lt hs
    exact (abs_sub_le _ (U h x) _).trans_lt (by linarith [hv x hx.1,hq x hx])

lemma power (ht : Tendsto τ R.l (𝓝 0)) (L : ℝ) :
    ∀ᶠ i in R.l, R.h i ^ (L+1) ≤ timeH (R.h i) (τ i) ^ L := by
  have h := ht.rexp.rpow_const (p := L) (Or.inl (Real.exp_pos _).ne')
  rw [Real.exp_zero,Real.one_rpow] at h
  filter_upwards [R.zero.eventually_lt h zero_lt_one,R.pos] with i hi hp
  rw [timeH,Real.mul_rpow hp.le (Real.exp_pos _).le,Real.rpow_add hp,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left hi.le (by positivity)

lemma lift_bound (hh : 0 < h) (hw : SupLE B.d f (h ^ a)) :
    SupLE B.d (lift U h f - U h) (h^(1+a)) := by
  intro x hx
  rw [lift,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hh,
    Real.rpow_add hh,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (hw x hx) hh.le

end Corner.LayerMatch
