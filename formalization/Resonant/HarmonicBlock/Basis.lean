module
public import Resonant.HarmonicBlock.Member

@[expose] public noncomputable section
namespace Corner.HarmonicBlock
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

open Module PacketFrame
variable {i : Fin r} {m : ℕ} {d : ℤ} {j : Fin r} {f g : Wave} {α : ℂ}
variable {ξ ζ u₀ w₀ : Wave} {β : ℂ}
variable {D : Cylinder} {p q : ℕ}
variable {L : Levels} {ψ : Traveling} {c : ℝ}

lemma coords (F : Quartic.Duo f g) (α β : ℂ) :
    bracket f (α • f + β • g) = α ∧ bracket g (α • f + β • g) = β := by
  rw [Quartic.combine F.fst F.fst F.snd,Quartic.combine F.snd F.fst F.snd,
    F.left_norm,F.right_norm,F.orth,F.symm]
  simp

lemma reconstruct (F : Quartic.Duo f g) (hw : Quartic.Spans f g u₀) :
    u₀ = bracket f u₀ • f + bracket g u₀ • g := by
  obtain ⟨α,β,rfl⟩ := hw
  rw [(coords F α β).1,(coords F α β).2]

lemma reverse (F : Quartic.Duo f g) (G : Quartic.Duo ξ ζ)
    (hf : Quartic.Spans ξ ζ f) (hg : Quartic.Spans ξ ζ g)
    (hw : Quartic.Spans ξ ζ u₀) : Quartic.Spans f g u₀ := by
  have hr : rapidWave u₀ := by
    obtain ⟨a,b,rfl⟩ := hw
    exact add_rapid (smul_rapid G.fst _) (smul_rapid G.snd _)
  have ht := F.project hr
  have he := (Quartic.change F G hf hg ht).span G hw
  have hz : bracket (Quartic.project f g u₀) (Quartic.project f g u₀) = 0 := by
    rw [ht.test F hr]
    exact (Quartic.perp_iff hr ht.1).mp he
  have ho := Quartic.norm_zero ht.1 (by rw [waveNorm,hz,Complex.zero_re,Real.sqrt_zero])
  exact ⟨_,_,sub_eq_zero.mp ho⟩

theorem in_band (P : Packets.System v M h)
    (H : Quartic.Isolated v (M i) L h c n m ξ) (hm : Centers.admissible (M i) m)
    (hb : ∀ σ, L h n m σ ∈ A) (hw : Quartic.Spans ξ (star ξ) f) :
    pair i m f ∈ PacketSpace.band v M h A := by
  let D := (P.bound i).data P.matchProfile m
  obtain ⟨d,e,F,hd,he⟩ := Quartic.select (D.spectrum (Orbit.regular (P.bound i) m)) H.index H.ord
  exact both P hm (hb false) (hb true) hd he (reverse F (Quartic.travel H.frame)
    (Quartic.covering H.frame hd) (Quartic.covering H.frame he) hw)

lemma scaled (hw : Quartic.Spans ξ ζ f) (α : ℂ) : Quartic.Spans ξ ζ (α • f) := by
  obtain ⟨a,b,rfl⟩ := hw
  exact ⟨α*a,α*b,by rw [smul_add,smul_smul,smul_smul]⟩

end Corner.HarmonicBlock
