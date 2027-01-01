module
public import Resonant.Quartic.Basis

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}


lemma remove (D : Realization v M h m) (E : Duo e d)
    (he : CMode v M h m a e) (hd : CMode v M h m b d)
    (hu : Solves v M h m f u) (h₁ : bracket e f = 0) (h₂ : bracket d f = 0) :
    Solves v M h m f (project e d u) := by
  have ha := (scalar D he hu).trans h₁
  have hb := (scalar D hd hu).trans h₂
  refine ⟨(E.project hu.1).1,fun w hw => ?_⟩
  rw [project,form_sub D hw hu.1 (add_rapid (smul_rapid E.fst _) (smul_rapid E.snd _)),
    form_add D hw (smul_rapid E.fst _) (smul_rapid E.snd _),form_mul D hw E.fst,form_mul D hw E.snd,
    hu.2 w hw,he.2.2 w hw,hd.2.2 w hw]
  linear_combination -bracket w e * ha - bracket w d * hb

structure Isolated (v : Normal) (M : Cylinder) (L : Levels) (h c : ℝ)
    (n m : ℕ) (ξ : Wave) : Prop where
  calibrated : Calibrated v
  valid : Strip.Valid M h
  index : 0 < n
  ord : ∀ σ, COrdered v M h m (modeIndex n σ) (L h n m σ)
  frame : PairFrame v M L h n m ξ
  pos : 0 < c
  bound : ∀ a e, CMode v M h m a e → c ≤ |a| ∨ ∃ σ, a = L h n m σ

lemma Isolated.outside (I : Isolated v M L h c n m ξ) (hu : Perp ξ (star ξ) u)
    (a : ℝ) (e : Wave) (he : CMode v M h m a e) : c ≤ |a| ∨ bracket e u = 0 := by
  rcases I.bound a e he with hc|⟨σ,rfl⟩
  · exact .inl hc
  exact .inr (hu.span (travel I.frame) (covering I.frame he))

lemma Isolated.complement (I : Isolated v M L h c n m ξ) (hf : rapidWave f) :
    ∃ u, Perp ξ (star ξ) u ∧ Solves v M h m (project ξ (star ξ) f) u ∧
      c * waveNorm u ≤ waveNorm f := by
  obtain ⟨S,hs⟩ := scale I.calibrated.lower
  let b := I.valid.bound S
  let D := b.data hs m
  have hr : Meridian.Regular D.prob := Orbit.regular b m
  obtain ⟨e,d,E,he,hd⟩ := select (D.spectrum hr) I.index I.ord
  have R := travel I.frame
  have hp := R.project hf
  have h₁ := covering I.frame he
  have h₂ := covering I.frame hd
  obtain ⟨u,hu⟩ := solve D hr hp.1 (fun g hg =>
    (I.outside hp 0 g hg).resolve_left (by simpa using I.pos))
  have ho := Quartic.change E R h₁ h₂ (E.project hu.1)
  have ht := remove D E he hd hu (hp.span R h₁) (hp.span R h₂)
  exact ⟨_,ho,ht,(norm_gap D hr hp.1 ht (I.outside ho)).trans (R.contract hf)⟩


end Corner.Quartic
