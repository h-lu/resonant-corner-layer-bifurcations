module
public import Resonant.Quartic.Split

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


lemma bracket_conj (hf : rapidWave f) (hg : rapidWave g) :
    conj (bracket f g) = bracket g f := by
  rw [(read (Meridian.mem hf)).bracket_eq (read (Meridian.mem hg)),
    (read (Meridian.mem hg)).bracket_eq (read (Meridian.mem hf)),
    map_div₀,Complex.conj_ofReal,inner_conj_symm]

lemma form_conj (D : Realization v M h m) (hf : rapidWave f) (hg : rapidWave g) :
    conj (cylinderForm v M h m f g) = cylinderForm v M h m g f := by
  rw [cylinderForm,cylinderForm,D.form_eq (lifted D.scale hf) (lifted D.scale hg),
    D.form_eq (lifted D.scale hg) (lifted D.scale hf),map_div₀,
    Complex.conj_ofReal]
  exact congrArg (· / (period:ℂ)) ((inner_conj_symm
    (D.prob.T (Meridian.lift D.scale hg)) (Meridian.lift D.scale hf)).trans (D.prob.symm _ _))

lemma inverse_symm (D : Realization v M h m) (hf : rapidWave f)
    (hu : CInverse v M h m f u) (hw : CInverse v M h m g w) :
    bracket u g = bracket f w := by
  rw [← hw.2.1 u hu.1,← form_conj D hw.1 hu.1,hu.2.1 w hw.1,
    bracket_conj hw.1 hf]

lemma real_value (D : Realization v M h m) (hf : rapidWave f) (hu : CInverse v M h m f u) :
    bracket f u = ((bracket f u).re : ℂ) := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  rw [bracket_conj hf hu.1,inverse_symm D hf hu hu]

lemma pairing (hv : Calibrated v) (hd : Strip.Valid M h)
    (hz : ¬ ∃ u, CMode v M h m 0 u) (hf : rapidWave f) :
    ∃! b, pairingValue v M h m f b := by
  obtain ⟨S,hs⟩ := scale hv.lower
  let b := hd.bound S
  let D := b.data hs m
  obtain ⟨u,hu,_,hh,_⟩ := D.inverse (Orbit.regular b m) hz hf
  refine ⟨(bracket f u).re,⟨u,hu,real_value D hf hu⟩,?_⟩
  rintro c ⟨w,hw,he⟩
  rw [hh w hw] at he
  rw [he,Complex.ofReal_re]


end Corner.Quartic
