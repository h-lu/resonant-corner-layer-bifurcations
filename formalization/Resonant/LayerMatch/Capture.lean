module
public import Resonant.LayerMatch.Recover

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

def Captured (B : Base N) (U : Family N) (A : ℝ) (M : ℕ) (θ h t r : ℝ)
    (C : ClusterChart N k) :=
  ∀ u, Layer B.d B.d.surface A M θ h u →
    ∃! x, x ∈ rootBall C t r ∧ Same B.d u (lift U h (C.w t x))

lemma capture (hh : 0 < h)
    (hs : ClusterSlice B.d U β.field c H h t T' J' I C)
    (hb : ∀ u, Layer B.d B.d.surface A' M' θ h u → SupLE B.d (u - U h) (h*H^(T'+J'))) :
    Captured B U A' M' θ h t (H^T') C := by
  intro f hf
  obtain ⟨x,hx,hg,hy⟩ := hs.2.2.1 f hf.2.1.1 (hb f hf)
  obtain ⟨_,_,ha⟩ := hs.2.2.2
  refine ⟨x,⟨⟨hx,hg⟩,hy⟩,?_⟩
  rintro y ⟨⟨he,_⟩,hd⟩
  exact same hh hs.1 (ha y he).1 (ha x hx).1 (EqOn.trans (EqOn.symm hd) hy)

lemma near_power (ht : Tendsto τ R.l (𝓝 0)) (L : ℝ) :
    ∀ᶠ i in R.l, timeH (R.h i) (τ i) ^ L ≤ 2 * R.h i ^ L := by
  have h := ht.rexp.rpow_const (p := L) (Or.inl (Real.exp_pos _).ne')
  rw [Real.exp_zero,Real.one_rpow] at h
  filter_upwards [h.eventually (Iic_mem_nhds (one_lt_two : (1:ℝ)<2)),R.pos] with i hi hp
  rw [timeH,Real.mul_rpow hp.le (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

lemma small (G : Source ν₀ Y₀ L₁ ψ β U P₃) (ht : Tendsto τ R.l (𝓝 0))
    (ho : Orders M' θ) (hm : L < m₀ M' θ) (A' : ℝ) :
    ∀ᶠ i in R.l, ∀ u, Layer B.d B.d.surface A' M' θ (timeH (R.h i) (τ i)) u →
      SupLE B.d (u - U (timeH (R.h i) (τ i))) (timeH (R.h i) (τ i) * R.h i ^ L) := by
  have he := (Isolate.move ht).down.eventually (class_small B.ok G.hv G.assembly.label
    G.assembly.reference ho A' hm)
  filter_upwards [he,near_power ht L,R.pos] with i hi hq hp u hu x hx
  have hh : 0 < timeH (R.h i) (τ i) := by unfold timeH; positivity
  have h := hi u hu x hx
  change |diff U (timeH (R.h i) (τ i)) u x| < timeH (R.h i) (τ i) ^ L / 4 at h
  rw [diff,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh),
    inv_mul_lt_iff₀ hh] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_pos_of_pos hp L]) hh.le)

end Corner.LayerMatch
