module
public import Resonant.Compass.Direction

@[expose] public noncomputable section
namespace Corner.Compass
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}


def angles (v : Normal) (M : Cylinder) : PhaseFamily :=
  fun h n _ => Envelope.profile v M 1 (meridianK M h n)

def reference (v : Normal) (M : Cylinder) (h : ℝ) (n : ℕ) :=
  tensor v.φ ((fun x => phase (n*x)) * (phase ∘ angles v M h n 0))

def Choice (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (c h : ℝ) :=
  ∀ n, NearEnergy v M L c h n 0 →
    PairFrame v M L h n 0 (ψ h n 0) ∧ Oriented (reference v M h n) (ψ h n 0)

lemma choose (hv : Calibrated v) (hb : Envelope.Smooth (betaZero v M))
    (S : Scale) (L : Levels) (c C : ℝ) :
    ∃ ψ, ∀ h, BandAt v M S L c C h → Choice v M L ψ c h := by
  have available (h : ℝ) (n : ℕ) :
      ∃ f, BandAt v M S L c C h → NearEnergy v M L c h n 0 →
        PairFrame v M L h n 0 f ∧ Oriented (reference v M h n) f := by
    by_cases ht : BandAt v M S L c C h ∧ NearEnergy v M L c h n 0
    · obtain ⟨e,d,E⟩ := space ht.1 ht.2
      obtain ⟨u,hu⟩ := frame E
      have hh : rapidWave (reference v M h n) :=
        (ht.1.point ht.2).mode_rapid hb (Ripple.ground_ok hv)
      obtain ⟨w,hw⟩ := orient hu hh
      exact ⟨w,fun _ _ => hw⟩
    exact ⟨0,fun he hn => (ht ⟨he,hn⟩).elim⟩
  choose u hu using available
  exact ⟨fun h n _ => u h n,fun h hh n hn => hu h n hh hn⟩

lemma traveling (ht : M.toroidal = false) (hb : Envelope.Smooth (betaZero v M))
    (hc : Choice v M L ψ c h) (hn : NearEnergy v M L c h n m) :
    TravelingAt v M L ψ (angles v M) h n m := by
  have hx := hn.1.resolve_left (by simp [ht])
  subst m
  obtain ⟨he,hp,hd⟩ := Envelope.phase_law hb h n
  exact ⟨(hc n hn).1,he,hp,fun h => by simp [ht] at h,hd⟩

lemma demodulated (v : Normal) (M : Cylinder) (h : ℝ) (n : ℕ) :
    demodulate n (reference v M h n) = LeadingWave v (angles v M h n 0) := by
  funext z x
  simp only [demodulate,reference,tensor,Pi.mul_apply,axial,angular,Function.comp_apply,
    LeadingWave,phase,Complex.ofReal_neg,mul_neg,Complex.exp_neg]
  field_simp


end Corner.Compass
