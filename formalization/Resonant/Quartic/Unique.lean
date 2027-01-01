module
public import Resonant.Quartic.Restricted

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


lemma Isolated.difference (I : Isolated v M L h c n m ξ) (hf : rapidWave f)
    (hg : rapidWave g) (hu : Restricted v M h m ξ f u) (hw : Restricted v M h m ξ g w) :
    c * waveNorm (u-w) ≤ waveNorm (f-g) := by
  obtain ⟨S,hs⟩ := scale I.calibrated.lower
  let D := (I.valid.bound S).data hs m
  refine I.bound_norm (sub_rapid hf hg) ⟨hu.1.sub (travel I.frame) hw.1,?_⟩
  intro a ha
  rw [form_sub D ha.1 hu.1.1 hw.1.1,hu.2 _ ha,hw.2 _ ha,bracket_sub ha.1 hf hg]

lemma Isolated.restricted (I : Isolated v M L h c n m ξ) (hf : rapidWave f) :
    ∃! u, Restricted v M h m ξ f u := by
  obtain ⟨u,hu,he,_⟩ := I.complement hf
  have hr : Restricted v M h m ξ f u :=
    ⟨hu,fun w hw => (he.2 _ hw.1).trans (hw.test (travel I.frame) hf)⟩
  refine ⟨u,hr,fun w hw => ?_⟩
  have hh := I.difference hf hf hw hr
  rw [sub_self,show waveNorm 0 = 0 by simp [waveNorm,bracket_zero zero_rapid]] at hh
  have hz := le_of_mul_le_mul_left (hh.trans_eq (mul_zero c).symm) I.pos
  exact sub_eq_zero.mp (norm_zero (sub_rapid hw.1.1 hu.1) (le_antisymm hz (wave_nonneg _)))

lemma Isolated.value (I : Isolated v M L h c n m ξ) (hf : rapidWave f)
    (hu : Restricted v M h m ξ f u) : bracket f u = ((bracket f u).re : ℂ) := by
  obtain ⟨S,hs⟩ := scale I.calibrated.lower
  let D := (I.valid.bound S).data hs m
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  have he := hu.2 u hu.1
  rw [bracket_conj hf hu.1.1,← he,← form_conj D hu.1.1 hu.1.1,he,
    bracket_conj hu.1.1 hf]


end Corner.Quartic
