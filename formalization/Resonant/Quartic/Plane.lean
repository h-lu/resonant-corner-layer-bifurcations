module
public import Resonant.Quartic.Algebra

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


structure Duo (e d : Wave) : Prop where
  fst : rapidWave e
  snd : rapidWave d
  left_norm : bracket e e = 1
  right_norm : bracket d d = 1
  orth : bracket e d = 0

def Perp (e d f : Wave) := rapidWave f ∧ bracket e f = 0 ∧ bracket d f = 0
def Spans (e d f : Wave) := ∃ a b : ℂ, f = a • e + b • d
def project (e d f : Wave) := f - (bracket e f • e + bracket d f • d)

lemma Duo.symm (E : Duo e d) : bracket d e = 0 := by
  rw [← bracket_conj E.fst E.snd,E.orth,map_zero]

lemma travel (hf : PairFrame v M L h n m f) : Duo f (star f) :=
  ⟨hf.1,star_rapid hf.1,hf.2.1,by rw [Packets.bracket_star,hf.2.1,map_one],hf.2.2.1⟩

lemma covering (hf : PairFrame v M L h n m f) (he : CMode v M h m (L h n m σ) e) :
    Spans f (star f) e := by
  obtain ⟨a,b,hh⟩ := hf.2.2.2 σ e he
  exact ⟨a,b,funext fun z => funext fun x => hh z x⟩

lemma combine (hf : rapidWave f) (he : rapidWave e) (hd : rapidWave d) (α β : ℂ) :
    bracket f (α • e + β • d) = α*bracket f e + β*bracket f d := by
  rw [bracket_add hf (smul_rapid he _) (smul_rapid hd _),bracket_mul hf he,bracket_mul hf hd]

lemma perp_iff (hf : rapidWave f) (he : rapidWave e) : bracket f e = 0 ↔ bracket e f = 0 := by
  rw [← bracket_conj hf he,map_eq_zero_iff _ (RingHom.injective _)]

lemma Perp.span (h : Perp e d f) (E : Duo e d) (hu : Spans e d u) : bracket u f = 0 := by
  obtain ⟨α,β,rfl⟩ := hu
  rw [← bracket_conj h.1 (add_rapid (smul_rapid E.fst _) (smul_rapid E.snd _)),
    combine h.1 E.fst E.snd,(perp_iff h.1 E.fst).mpr h.2.1,(perp_iff h.1 E.snd).mpr h.2.2]
  simp

lemma Duo.project (E : Duo e d) (hf : rapidWave f) : Perp e d (Quartic.project e d f) := by
  have hg := add_rapid (smul_rapid E.fst (bracket e f)) (smul_rapid E.snd (bracket d f))
  refine ⟨sub_rapid hf hg,?_,?_⟩
  · rw [Quartic.project,bracket_sub E.fst hf hg,combine E.fst E.fst E.snd,E.left_norm,E.orth]
    ring
  rw [Quartic.project,bracket_sub E.snd hf hg,combine E.snd E.fst E.snd,E.symm,E.right_norm]
  ring


end Corner.Quartic
