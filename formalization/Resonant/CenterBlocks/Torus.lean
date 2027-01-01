module
public import Resonant.CenterBlocks.Inverse

@[expose] public noncomputable section
namespace Corner.CenterBlocks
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
open HarmonicBlock
variable {V W : Packet 1} {T : Fin k → Packet 1}

open CenterRank
variable {J : ℕ → ℝ} {F : E k → E k}

theorem torus_coefficients (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T) (hj : ModelCoefficients v (single D) h T x J) :
    J 3 = 0 ∧ ∃ α β, packetSum T x = two (0:Fin 1) m (ψ h n m) (α,β) ∧
      ‖x‖^2 = 2*(‖α‖^2+‖β‖^2) ∧ RealQuartic v D h m (twoWave (ψ h n m) α β) (2*J 4) := by
  obtain ⟨α,β,hx,hn⟩ := torus R hm he x
  have hh : packetSum T x = pair 0 m (twoWave (ψ h n m) α β) := hx
  have hf := Quartic.two R.cc.frame.1 α β
  refine ⟨?_,α,β,hx,hn,torus_fourth R hm he hf hh hj⟩
  have hc := hj.2.2.2.1
  rw [hh,cubic_zero hm R.cc.valid (active R hm) hf,zero_div] at hc
  exact hc

lemma torus_estimate (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T) (hj : ModelCoefficients v (single D) h T x J)
    (hx : packetSum T x = two (0:Fin 1) m (ψ h n m) (α,β))
    {B C ε : ℝ} (hε : 0 ≤ ε)
    (hq : ∃ Q, RealQuartic v D h m (twoWave (ψ h n m) α β) Q ∧
      |Q - quartic B C α β| ≤ ε*(‖α‖+‖β‖)^4) :
    |2*J 4 - quartic B C α β| ≤ ε * ‖x‖^4 := by
  obtain ⟨P⟩ := R.system
  have hn : ‖x‖^2 = 2*(‖α‖^2 + ‖β‖^2) := by
    rw [← norm_sq P.S he,hx,two_mass (M := single D) (i := 0) R.active hm
      (Quartic.travel R.cc.frame)]
  have hb : ‖α‖+‖β‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [sq_nonneg (‖α‖-‖β‖)]
  have hf := Quartic.two R.cc.frame.1 α β
  obtain ⟨Q,hQ,hu⟩ := hq
  rw [((allowed R hm).real hf).unique hQ (torus_fourth R hm he hf hx hj)] at hu
  exact hu.trans (by gcongr)

end Corner.CenterBlocks
