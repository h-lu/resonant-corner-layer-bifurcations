module
public import Resonant.FormSpeed.Laws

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


lemma span_of_orth (E : Quartic.Duo e d) (hf : rapidWave f)
    (ho : ∀ w, Perp e d w → bracket w f = 0) : Spans e d f := by
  have hw := E.project hf
  have hh : waveNorm (Quartic.project e d f) = 0 := by
    rw [waveNorm,hw.test E hf,ho _ hw,Complex.zero_re,Real.sqrt_zero]
  exact ⟨_,_,sub_eq_zero.mp (Quartic.norm_zero hw.1 hh)⟩

lemma change_basis (E : Quartic.Duo e d) (F : Quartic.Duo ξ ζ)
    (hξ : Spans e d ξ) (hζ : Spans e d ζ)
    (hf : rapidWave f) (hs : Spans e d f) : Spans ξ ζ f :=
  span_of_orth F hf fun _ hw =>
    (perp_iff hw.1 hf).mpr ((Quartic.change F E hξ hζ hw).span E hs)

lemma reflected (hf : CMode v M h m a f) : CMode v M h m a (star f) := by
  refine ⟨star_rapid hf.1,by rw [Packets.bracket_star,hf.2.1,map_one],fun w hw => ?_⟩
  have he := congrArg (starRingEnd ℂ) (hf.2.2 (star w) (star_rapid hw))
  rw [cylinderForm,← Packets.form_star,← Packets.conj_wave (star_rapid hw),← Packets.conj_wave hf.1,
    map_mul,Complex.conj_ofReal,← Packets.bracket_star,star_star] at he
  exact he

lemma orth_coord (he : Meridian.Rep (Meridian.unit • Y) e) (hw : rapidWave w)
    (he' : bracket e w = 0) : ⟪Y,rep w⟫_ℂ = 0 := by
  have ht := he.scalar (read (Meridian.mem hw))
  rw [he',mul_zero,inner_smul_left] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by simp [(Real.sqrt_pos.mpr Meridian.positive).ne'])

lemma covering (hf : rapidWave f) (E : Quartic.Duo e d)
    (he : Meridian.Rep (Meridian.unit • R.basis i) e)
    (hd : Meridian.Rep (Meridian.unit • R.basis j) d)
    (hi : Inside R i j (Meridian.lift S hf)) : Spans e d f := by
  apply span_of_orth E hf
  intro w hw
  rw [(read (Meridian.mem hw.1)).bracket_eq (read (Meridian.mem hf)),
    ← R.basis.tsum_inner_mul_inner]
  suffices (∑' k, ⟪rep w,R.basis k⟫_ℂ * ⟪R.basis k,rep f⟫_ℂ) = 0 by rw [this,zero_div]
  refine Eq.trans (b := ∑' _ : ℕ, (0:ℂ)) (tsum_congr ?_) (by simp)
  intro k
  rw [← inner_conj_symm (𝕜 := ℂ) (rep w) (R.basis k)]
  by_cases h₁ : k = i
  · rw [h₁,orth_coord he hw.1 hw.2.1,map_zero,zero_mul]
  by_cases h₂ : k = j
  · rw [h₂,orth_coord hd hw.1 hw.2.2,map_zero,zero_mul]
  rw [show ⟪R.basis k,rep f⟫_ℂ = 0 from hi k h₁ h₂,mul_zero]


end Corner.Compass
