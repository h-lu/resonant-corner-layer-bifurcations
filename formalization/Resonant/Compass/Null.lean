module
public import Resonant.Compass.Space
public import Resonant.Carrier.Pairing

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


lemma quadratic (a b c : ℂ) (hc : c ≠ 0) : ∃ t : ℂ, a + b*t + c*t^2 = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (show 0 < 2 by decide)
  refine ⟨(z-b)/(2*c),?_⟩
  field_simp
  linear_combination hz

lemma left_add (hf : rapidWave f) (hg : rapidWave g) (hu : rapidWave u) :
    bracket (f+g) u = bracket f u + bracket g u :=
  Carrier.add_left hf hg hu

lemma left_mul (hf : rapidWave f) (hg : rapidWave g) (α : ℂ) :
    bracket (α • f) g = conj α * bracket f g := by
  rw [← bracket_conj hg (smul_rapid hf _),bracket_mul hg hf,map_mul,bracket_conj hg hf]

lemma diag (hf : rapidWave f) : bracket f f = (waveNorm f:ℂ)^2 := by
  have he := read (Meridian.mem hf)
  rw [he.bracket_eq he,FlatForm.diagonal he,mul_div_cancel_left₀ _ period_ne,Complex.ofReal_pow]

lemma null_combo (E : Quartic.Duo e d) :
    ∃ u, Spans e d u ∧ rapidWave u ∧ u ≠ 0 ∧ bracket (star u) u = 0 := by
  by_cases hd : bracket (star d) d = 0
  · refine ⟨d,⟨0,1,by simp⟩,E.snd,?_,hd⟩
    intro he
    exact zero_ne_one ((bracket_zero E.snd).symm.trans
      ((congrArg (bracket d) he.symm).trans E.right_norm))
  obtain ⟨t,ht⟩ := quadratic (bracket (star e) e)
    (bracket (star e) d + bracket (star d) e) _ hd
  have hu := add_rapid E.fst (smul_rapid E.snd t)
  refine ⟨_,⟨1,t,by rw [one_smul]⟩,hu,?_,?_⟩
  · intro he
    have h := bracket_add E.fst E.fst (smul_rapid E.snd t)
    rw [he,bracket_zero E.fst,E.left_norm,bracket_mul E.fst E.snd,E.orth,mul_zero,add_zero] at h
    exact zero_ne_one h
  have h₁ := star_rapid E.fst
  have h₂ := star_rapid E.snd
  rw [star_add,star_scale,left_add h₁ (smul_rapid h₂ _) hu,left_mul h₂ hu,starRingEnd_self_apply,
    bracket_add h₁ E.fst (smul_rapid E.snd _),bracket_add h₂ E.fst (smul_rapid E.snd _),
    bracket_mul h₁ E.snd,bracket_mul h₂ E.snd]
  linear_combination ht


end Corner.Compass
