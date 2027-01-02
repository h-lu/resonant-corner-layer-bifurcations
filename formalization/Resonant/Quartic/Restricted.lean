module
public import Resonant.Quartic.Complement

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


def Restricted (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (ξ f u : Wave) :=
  Perp ξ (star ξ) u ∧ ∀ w, Perp ξ (star ξ) w →
    cylinderForm v M h m w u = bracket w f

lemma Perp.sub (R : Duo e d) (hu : Perp e d u) (hw : Perp e d w) : Perp e d (u-w) :=
  ⟨sub_rapid hu.1 hw.1,by rw [bracket_sub R.fst hu.1 hw.1,hu.2.1,hw.2.1,sub_zero],
    by rw [bracket_sub R.snd hu.1 hw.1,hu.2.2,hw.2.2,sub_zero]⟩

lemma test_remove (D : Realization v M h m) (E : Duo e d)
    (he : CMode v M h m a e) (hd : CMode v M h m b d)
    (hu : Perp e d u) (hw : rapidWave w) :
    cylinderForm v M h m (project e d w) u = cylinderForm v M h m w u := by
  rw [← form_conj D hu.1 (E.project hw).1,← form_conj D hu.1 hw]
  congr 1
  rw [project,form_sub D hu.1 hw (add_rapid (smul_rapid E.fst _) (smul_rapid E.snd _)),
    form_add D hu.1 (smul_rapid E.fst _) (smul_rapid E.snd _),
    form_mul D hu.1 E.fst,form_mul D hu.1 E.snd,he.2.2 _ hu.1,hd.2.2 _ hu.1,
    (perp_iff hu.1 E.fst).mpr hu.2.1,(perp_iff hu.1 E.snd).mpr hu.2.2]
  ring

lemma Isolated.full (I : Isolated v M L h c n m ξ) (D : Realization v M h m)
    (hr : Meridian.Regular D.prob) (hf : rapidWave f) (hu : Restricted v M h m ξ f u) :
    Solves v M h m (project ξ (star ξ) f) u := by
  obtain ⟨e,d,E,he,hd⟩ := select (D.spectrum hr) I.index I.ord
  have R := travel I.frame
  have h₁ := covering I.frame he
  have h₂ := covering I.frame hd
  have hp := R.project hf
  have lift₀ : ∀ {g}, Perp ξ (star ξ) g → Perp e d g :=
    fun ht => ⟨ht.1,ht.span R h₁,ht.span R h₂⟩
  refine ⟨hu.1.1,fun w hw => ?_⟩
  have ho := Quartic.change E R h₁ h₂ (E.project hw)
  rw [← test_remove D E he hd (lift₀ hu.1) hw,hu.2 _ ho,← ho.test R hf,
    ← bracket_conj hp.1 ho.1,(lift₀ hp).test E hw,bracket_conj hp.1 hw]

lemma Isolated.bound_norm (I : Isolated v M L h c n m ξ) (hf : rapidWave f)
    (hu : Restricted v M h m ξ f u) : c * waveNorm u ≤ waveNorm f := by
  obtain ⟨S,hs⟩ := scale I.calibrated.lower
  let b := I.valid.bound S
  let D := b.data hs m
  have hr : Meridian.Regular D.prob := Orbit.regular b m
  have R := travel I.frame
  exact (norm_gap D hr (R.project hf).1 (I.full D hr hf hu) (I.outside hu.1)).trans (R.contract hf)


end Corner.Quartic
