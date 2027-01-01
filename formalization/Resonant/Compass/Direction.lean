module
public import Resonant.Compass.Frame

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


def Oriented (f u : Wave) : Prop :=
  bracket f u = (‖bracket f u‖:ℂ) ∧ ‖bracket f (star u)‖ ≤ ‖bracket f u‖

lemma phase_choice (a : ℂ) : ∃ b : ℂ, ‖b‖ = 1 ∧ b*a = (‖a‖:ℂ) := by
  by_cases ha : a = 0
  · exact ⟨1,norm_one,by simp [ha]⟩
  exact ⟨(‖a‖:ℂ)/a,by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr ha)],div_mul_cancel₀ _ ha⟩

lemma swap_frame (hu : PairFrame v M L h n m u) : PairFrame v M L h n m (star u) := by
  have E := travel hu
  refine ⟨E.snd,E.right_norm,?_,fun σ w hw => ?_⟩
  · change bracket (star u) (star (star u)) = 0
    rw [star_star,E.symm]
  obtain ⟨a,b,h⟩ := Quartic.covering hu hw
  refine ⟨b,a,?_⟩
  rw [add_comm] at h
  simpa only [Pi.star_apply,star_star] using (show ∀ z x,
    w z x = b * star (u z x) + a * u z x from fun z x => congrFun (congrFun h z) x)

lemma rotate (hu : PairFrame v M L h n m u) (ha : ‖α‖ = 1) :
    PairFrame v M L h n m (α • u) := by
  have E := travel hu
  have h₀ := smul_rapid hu.1 α
  have h₁ : bracket (α • u) (α • u) = 1 := by
    rw [left_mul hu.1 h₀,bracket_mul hu.1 hu.1,E.left_norm,mul_one,Complex.conj_mul',ha]
    simp
  have h₂ : bracket (α • u) (star (α • u)) = 0 := by
    rw [star_scale,left_mul hu.1 (smul_rapid E.snd _),bracket_mul hu.1 E.snd,E.orth,
      mul_zero,mul_zero]
  refine ⟨h₀,h₁,h₂,fun σ f hf => ?_⟩
  obtain ⟨a,b,h⟩ := Quartic.covering hu hf
  have hα : α ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have he : f = (a/α) • (α • u) + (b/conj α) • star (α • u) := by
    rw [star_scale,smul_smul,smul_smul,div_mul_cancel₀ _ hα,div_mul_cancel₀ _ (by simp [hα]),h]
  exact ⟨_,_,fun z x => congrFun (congrFun he z) x⟩

lemma orient (hu : PairFrame v M L h n m u) (hf : rapidWave f) :
    ∃ w, PairFrame v M L h n m w ∧ Oriented f w := by
  have he : ∃ g, PairFrame v M L h n m g ∧ ‖bracket f (star g)‖ ≤ ‖bracket f g‖ := by
    rcases le_total ‖bracket f (star u)‖ ‖bracket f u‖ with h|h
    · exact ⟨u,hu,h⟩
    exact ⟨_,swap_frame hu,by rwa [star_star]⟩
  obtain ⟨g,hg,hh⟩ := he
  obtain ⟨a,ha,h₁⟩ := phase_choice (bracket f g)
  refine ⟨_,rotate hg ha,?_⟩
  rw [Oriented,bracket_mul hf hg.1,star_scale,bracket_mul hf (star_rapid hg.1),
    norm_mul,norm_mul,RCLike.norm_conj,ha,one_mul,one_mul]
  exact ⟨h₁,hh⟩


end Corner.Compass
