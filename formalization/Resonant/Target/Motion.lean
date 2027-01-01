module
public import Resonant.Target.Mean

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

lemma Varies.restrict (h : Varies I F) (hs : J ⊆ I) : Varies J F := by
  intro r u hr hu
  obtain ⟨v,hv⟩ := h r u hr hu
  exact ⟨v,fun _ ht => hv.1 _ (hs ht),fun _ hε =>
    (hv.2 _ hε).mono fun _ he _ ht => he _ (hs ht)⟩

lemma Varies.shift (h : Varies I F) (g : Line) :
    Varies I (fun r t => F r t + g t) := by
  intro r u hr hu
  obtain ⟨v,hv⟩ := h r u hr hu
  refine ⟨v,Directional.of_remainder ?_⟩
  intro ε hε
  filter_upwards [hv.2 ε hε] with a ha t ht
  rw [add_sub_add_right_eq_sub]
  exact ha t ht

lemma Varies.offset (h : Varies I F) (hx : x ∈ I) :
    Varies I (fun r t => F r t - F r x) := by
  intro r u hr hu
  obtain ⟨v,hv⟩ := h r u hr hu
  refine ⟨fun t => v t - v x,Directional.of_remainder ?_⟩
  intro ε hε
  filter_upwards [hv.2 _ (half_pos hε)] with a ha t ht
  rw [smul_sub,sub_sub_sub_comm (F _ t) (F _ x),sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (ha t ht) (ha x hx)).trans_eq
    (by rw [← add_mul,add_halves]))

structure Motion (I : Set ℝ) (M : Controls → Line) : Prop where
  smooth : ∀ r u, Box r → Box u → ∀ᶠ b in 𝓝 (0:ℝ), ∀ t ∈ I,
    ContDiffAt ℝ ∞ (M (move r u b)) t
  values : Varies I M
  first : Varies I (fun r => deriv (M r))
  second : Varies I (fun r => iteratedDeriv 2 (M r))

lemma Motion.restrict (h : Motion I M) (hs : J ⊆ I) : Motion J M :=
  ⟨fun r u hr hu => (h.smooth r u hr hu).mono fun _ hb _ ht => hb _ (hs ht),
    h.values.restrict hs,h.first.restrict hs,h.second.restrict hs⟩

lemma motion {H : ℕ → ℝ} {hh : Down H} {P : ℕ → Controls → Line}
    (hp : Control.Interval hh q P) :
    ∀ᶠ i in atTop, Motion (timeBox (H i) q) (P i) := by
  obtain ⟨_,_,h₀⟩ := hp.first 0
  obtain ⟨_,_,h₁⟩ := hp.first 1
  obtain ⟨_,_,h₂⟩ := hp.first 2
  simp only [iteratedDeriv_zero] at h₀
  simp only [iteratedDeriv_one] at h₁
  filter_upwards [hp.regular,h₀,h₁,h₂] with i hi h₀ h₁ h₂
  exact ⟨hi,fun r u hr hu => (h₀ r u hr hu).imp fun _ hv => hv.1,
    fun r u hr hu => (h₁ r u hr hu).imp fun _ hv => hv.1,
    fun r u hr hu => (h₂ r u hr hu).imp fun _ hv => hv.1⟩


end Corner.Target
