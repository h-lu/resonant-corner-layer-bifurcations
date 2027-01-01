module
public import Resonant.Compass.Null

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


lemma scale_span (hu : Spans e d u) (α : ℂ) : Spans e d (α • u) := by
  obtain ⟨a,b,rfl⟩ := hu
  exact ⟨α*a,α*b,by rw [smul_add,smul_smul,smul_smul]⟩

lemma null_unit (E : Quartic.Duo e d) :
    ∃ u, Spans e d u ∧ Quartic.Duo u (star u) := by
  obtain ⟨u,hu,hf,hne,ho⟩ := null_combo E
  let a := ((waveNorm u)⁻¹:ℝ)
  have ha : 0 < waveNorm u :=
    (wave_nonneg u).lt_of_ne (fun he => hne (norm_zero hf he.symm))
  have ht := smul_rapid hf (a:ℂ)
  have hh : bracket ((a:ℂ) • u) ((a:ℂ) • u) = 1 := by
    rw [diag ht,Trial.wave_smul hf,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_cancel₀ ha.ne',Complex.ofReal_one,one_pow]
  refine ⟨_,scale_span hu a,ht,star_rapid ht,hh,by rw [Packets.bracket_star,hh,map_one],?_⟩
  rw [star_scale,left_mul hf (smul_rapid (star_rapid hf) _) _,bracket_mul hf (star_rapid hf),
    (perp_iff hf (star_rapid hf)).mpr ho,mul_zero,mul_zero]

lemma Space.frame (H : Space v M L h n m e d) (F : Quartic.Duo u (star u))
    (hu : Spans e d u) : PairFrame v M L h n m u := by
  refine ⟨F.fst,F.left_norm,F.orth,fun σ f hf => ?_⟩
  obtain ⟨a,b,he⟩ := change_basis H.toDuo F hu (H.closed hu) hf.1 (H.spans σ f hf)
  exact ⟨a,b,fun z x => congrFun (congrFun he z) x⟩

theorem frame (H : Space v M L h n m e d) : ∃ u, PairFrame v M L h n m u := by
  obtain ⟨u,hu,hh⟩ := null_unit H.toDuo
  exact ⟨u,H.frame hh hu⟩

lemma frame_in (H : Space v M L h n m e d) (hu : PairFrame v M L h n m u) :
    Spans e d u := by
  have h₁ := Quartic.covering hu H.left
  have h₂ := Quartic.covering hu H.right
  exact change_basis (travel hu) H.toDuo h₁ h₂ hu.1 ⟨1,0,by simp⟩


end Corner.Compass
