module
public import Resonant.Isolate.Pencil
public import Resonant.Isolate.Trace
public import Resonant.Crossing.Velocity

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}

/-- Pin the implicit branch to its ordered index, even if no global spectral
gap has been specified. -/
lemma track (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε)
    (hv : Simple (potential B U h) (reduced B U i h) v)
    (hV : Tendsto V₀ (𝓝 h) (𝓝 v))
    (hf : ∀ᶠ t in 𝓝 h, Fixed (potential B U t) (b₀ t) (V₀ t)) :
    reduced B U i =ᶠ[𝓝 h] b₀ := by
  by_contra hn
  have hne : ∃ᶠ t in 𝓝 h, reduced B U i t ≠ b₀ t := not_eventually.mp hn
  let A := {t | reduced B U i t ≠ b₀ t}
  have : NeBot (𝓝[A] h) := frequently_iff_neBot.mp hne
  let L := Ultrafilter.of (𝓝[A] h)
  have hl : (L : Filter ℝ) ≤ 𝓝[A] h := Ultrafilter.of_le _
  have hm := hl.trans nhdsWithin_le_nhds
  have hw : ∀ᶠ t in 𝓝 h, ∃ w, ‖w‖ = 1 ∧ Fixed (potential B U t) (reduced B U i t) w :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ ht' => (hs _ ht').fixed i
  let W := fun t => if hg : ∃ w, ‖w‖ = 1 ∧ Fixed (potential B U t) (reduced B U i t) w
    then hg.choose else 0
  have hW : ∀ᶠ t in L, ‖W t‖ = 1 ∧ Fixed (potential B U t) (reduced B U i t) (W t) := by
    filter_upwards [hw.filter_mono hm] with t ht'
    rw [show W t = ht'.choose from dite_eq_left ht']
    exact ht'.choose_spec
  have hc := ((hs.lip i).continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht))
  obtain ⟨w,hw',h0,he⟩ := fixed_cluster
    ((potential_smooth hs ht).continuousAt.tendsto.mono_left hm) (hc.tendsto.mono_left hm) hW
  have hp : ∀ᶠ t in L, pair B (V₀ t) (W t) = 0 := by
    filter_upwards [hl self_mem_nhdsWithin,hf.filter_mono hm,hW] with t hn' h₁ h₂
    have hq := h₂.2.difference h₁
    rw [sub_self,zero_mul,map_zero] at hq
    exact (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hn')
  apply h0
  apply hv.trivial _ he
  have hc' : Continuous (fun p : X B × X B => pair B p.1 p.2) := by fun_prop
  exact tendsto_nhds_unique
    ((hc'.tendsto (v,w)).comp ((hV.mono_left hm).prodMk_nhds hw'))
    (tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm))

lemma local_frame (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε)
    (hv : Simple (potential B U h) (reduced B U i h) v) :
    ContDiffAt ℝ ∞ (reduced B U i) h ∧
    ∃ e : ℝ → X B, e h = v ∧ ∀ᶠ t in 𝓝 h,
      ContDiffAt ℝ ∞ e t ∧ pair B (e t) (e t) = 1 ∧
        Fixed (potential B U t) (reduced B U i t) (e t) := by
  obtain ⟨l,w,_,hw,hf⟩ := hv.local_pair
  have hp := potential_smooth hs ht
  have he : reduced B U i =ᶠ[𝓝 h] l ∘ potential B U := by
    apply track hs ht hv (V₀ := w ∘ potential B U)
    · rw [← hw]
      exact (hf.self_of_nhds.2.1.continuousAt.comp hp.continuousAt).tendsto
    exact (hp.continuousAt.eventually hf).mono fun _ hg => hg.2.2.2
  refine ⟨(hf.self_of_nhds.1.comp h hp).congr_of_eventuallyEq he,w ∘ potential B U,hw,?_⟩
  filter_upwards [hp.continuousAt.eventually hf,isOpen_Ioo.eventually_mem ht,he] with t hg ht' he'
  rw [he']
  exact ⟨hg.2.1.comp _ (potential_smooth hs ht'),hg.2.2⟩

end Corner.Isolate
