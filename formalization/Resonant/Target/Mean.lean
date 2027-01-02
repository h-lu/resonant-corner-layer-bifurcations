module
public import Resonant.Minimum.Result
public import Resonant.Prescription.Targets
public import Resonant.Pulse.Interpolate

@[expose] public noncomputable section
namespace Corner.Target
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Control Prescription
variable {F G M S : Controls → Line} {I J : Set ℝ} {r u : Controls}
  {C K D a b c x y t ε η ξ δ ν h L q : ℝ} {H : ℕ → ℝ} {z : Code}
  {N i n k j : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {d₀ J₂ pwr γ T₀ : ℝ} {hh : Down p.H}

def Varies (I : Set ℝ) (F : Controls → Line) :=
  ∀ r u, Box r → Box u → ∃ v : Line, UniformFirst I (fun a => F (move r u a)) v

def Edge (I : Set ℝ) (F G : Controls → Line) :=
  ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I,
    HasDerivAt (F (move r u a)) (G (move r u a) t) t

lemma Varies.diff (hf : Varies I F) (hr : Box r) (hu : Box u) (ht : t ∈ I) :
    DifferentiableAt ℝ (fun a => F (move r u a) t) 0 := by
  obtain ⟨v,hv⟩ := hf r u hr hu
  exact (hv.1 t ht).differentiableAt

lemma Varies.increment (hf : Varies I F) (hc : 0 < C)
    (hb : ∀ t ∈ I, Bound (fun r => F r t) C) (hr : Box r) (hu : Box u) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I, ‖F (move r u a) t - F r t‖ ≤ (2*C)*|a| := by
  obtain ⟨v,hv⟩ := hf r u hr hu
  filter_upwards [hv.2 C hc] with a ha t ht
  obtain ⟨w,hw,hk⟩ := (hb t ht _ hr).2 _ hu
  have he := (hv.1 t ht).unique hw
  have hd := ha t ht
  rw [FiniteMean.move_zero,he] at hd
  have ht' := norm_sub_le_norm_sub_add_norm_sub (F (move r u a) t - F r t) (a • w) 0
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs] at ht'
  apply ht'.trans
  exact (add_le_add hd (mul_le_mul_of_nonneg_left hk (abs_nonneg _))).trans_eq (by ring)

lemma Edge.bound (he : Edge I F G) (hi : Convex ℝ I)
    (hf : ∀ r u, Box r → Box u → ∀ t ∈ I, DifferentiableAt ℝ (fun a => F (move r u a) t) 0)
    (hg : Varies I G) (hc : 0 < C)
    (hb : ∀ t ∈ I, Bound (fun r => G r t) C) (hx : x ∈ I) (hy : y ∈ I) :
    Bound (fun r => F r x - F r y) ((2*C)*|x-y|) := by
  intro r hr
  have hs : ∀ t ∈ I, HasDerivAt (F r) (G r t) t := by
    simpa only [FiniteMean.move_zero] using (he r r hr hr).self_of_nhds
  constructor
  · rw [← Real.norm_eq_abs (x-y)]
    apply hi.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hs t ht).differentiableAt) _ hy hx
    intro t ht
    rw [(hs t ht).deriv]
    exact (hb t ht r hr).1.trans (by linarith)
  intro u hu
  have hd := ((hf r u hr hu _ hx).hasDerivAt.sub (hf r u hr hu _ hy).hasDerivAt)
  refine ⟨_,hd,Control.at_limit hd ?_⟩
  filter_upwards [he r u hr hu,hg.increment hc hb hr hu] with a ha hd
  have ht (t) (ht : t ∈ I) := (ha t ht).sub (hs t ht)
  have hk (t) (hz : t ∈ I) : ‖deriv (F (move r u a) - F r) t‖ ≤ (2*C)*|a| := by
    rw [(ht t hz).deriv]
    exact hd t hz
  simpa only [Pi.sub_apply,FiniteMean.move_zero,sub_sub_sub_comm (F (move r u a) x) (F r x),
    Real.norm_eq_abs,mul_right_comm (2*C) |a|] using
      hi.norm_image_sub_le_of_norm_deriv_le (fun t hz => (ht t hz).differentiableAt) hk hy hx


end Corner.Target
