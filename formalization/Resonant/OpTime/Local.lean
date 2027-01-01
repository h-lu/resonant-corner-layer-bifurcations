module
public import Resonant.OpTime.Uniform

@[expose] public noncomputable section
namespace Corner.OpTime
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Plane → ℝ} {t : E}

def Local (F : E → Plane → ℝ) (r : ℝ) (t : E) :=
  ∀ᶠ a in 𝓝 t, (∀ p, ContDiffAt ℝ ∞ (Function.uncurry F) (a,p)) ∧
    Periodic (F a) ∧ (∀ p : Plane, r < |p.1| → F a p = 0)

lemma Local.extend (hf : Local F r t) :
    ∃ G, Supported G r ∧ F =ᶠ[𝓝 t] G := by
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp hf
  let b : ContDiffBump t := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let G : E → Plane → ℝ := fun a p => b a * F a p
  have hz (a : E) (ha : a ∉ ball t δ) : ∀ᶠ x in 𝓝 a, b x = 0 := by
    have he : dist a t > δ/2 := by
      rw [mem_ball,not_lt] at ha
      linarith
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds he)]
      with x hx
    exact b.zero_of_le_dist (le_of_lt hx)
  refine ⟨G,⟨?_,?_,?_⟩,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    rintro ⟨a,p⟩
    by_cases ha : a ∈ ball t δ
    · exact (b.contDiff.comp contDiff_fst).contDiffAt.mul ((hg ha).1 p)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (hz a ha)] with x hx
    simp only [Function.uncurry,G,hx,zero_mul]
  · intro a z x
    unfold G
    by_cases ha : a ∈ ball t δ
    · exact congrArg (b a * ·) ((hg ha).2.1 z x)
    simp only [(hz a ha).self_of_nhds,zero_mul]
  · intro a p hp
    unfold G
    by_cases ha : a ∈ ball t δ
    · rw [(hg ha).2.2 p hp,mul_zero]
    rw [(hz a ha).self_of_nhds,zero_mul]
  filter_upwards [b.eventuallyEq_one] with x hx
  funext p
  exact (show G x p = F x p by unfold G; rw [show b x = 1 from hx,one_mul]).symm

lemma Local.entry (hf : Local F r t) (S : Scale) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun a => Strip.entry S (F a) i j) t := by
  obtain ⟨G,hg,he⟩ := hf.extend
  have hs : ContDiff ℝ ∞ (fun a => Strip.entry S (G a) i j) :=
    Orbit.smooth_op contDiff_const (Orbit.smooth_op hg.uniform.mult contDiff_const)
  exact hs.contDiffAt.congr_of_eventuallyEq (he.mono fun _ hi => congrArg (fun f =>
    Strip.entry S f i j) hi)

end Corner.OpTime
