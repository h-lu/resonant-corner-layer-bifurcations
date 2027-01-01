module
public import Resonant.CenterBlocks.Torus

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

def InteractionAt (v : Normal) (D : Cylinder) (ψ : Traveling)
    (h : ℝ) (n m : ℕ) (B C c : ℝ) :=
  Coefficients v D h m (ψ h n m) B C ∧
    c ≤ B ∧ c*h^8 ≤ |B+C| ∧ c*h^8 ≤ |B-C|

theorem torus_limit (hv : Calibrated v) (hd : ModelSmooth D) (ht : D.toroidal = true)
    (hw : Waves v D L ψ) (hs : SeparateDegrees v D) (hi : Interaction v D L ψ) :
    ∃ B C : ℝ → ℕ → ℕ → ℝ, ∃ c > 0,
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
        InteractionAt v D ψ h n m (B h n m) (C h n m) c) ∧
      ∀ K > (0:ℝ), ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
        ∀ {k} {T : Fin k → Packet 1}, MFrame v (single D) h (box h) T →
        ∀ x : E k, ∀ J, ModelCoefficients v (single D) h T x J →
        ∀ α β : ℂ, packetSum T x = two (0:Fin 1) m (ψ h n m) (α,β) →
          J 3 = 0 ∧ |2*J 4 - quartic (B h n m) (C h n m) α β| ≤ a*h^K*‖x‖^4 := by
  obtain ⟨b,⟨_,_,_,_,_,hb⟩,c,hc,B,C,hm,hb',hq,_⟩ := hi
  refine ⟨B,C,min c (b/2),by positivity,?_,?_⟩
  · filter_upwards [hm,hb' (b/2) (by positivity)] with h he hf n m hnm
    obtain ⟨h₀,h₁,h₂⟩ := he n m hnm
    have h₃ := mul_le_mul_of_nonneg_right (min_le_left c (b/2)) (by positivity : 0 ≤ h^8)
    exact ⟨h₀,(min_le_right ..).trans (by linarith [abs_le.mp (hf n m hnm)]),
      h₃.trans h₁,h₃.trans h₂⟩
  intro K hK
  obtain ⟨a,ha,he⟩ := hq K hK
  refine ⟨a,ha,?_⟩
  filter_upwards [he,CenterRank.selected hv hd hw (fun _ => hs)] with h hh hr n m hnm k T hT x J hJ α β hx
  have R := hr n m ⟨Or.inl ht,hnm.1,hnm.2.2⟩
  have := R.cc.valid.hp
  exact ⟨(torus_coefficients R hnm.2.1 hT hJ).1,
    torus_estimate R hnm.2.1 hT hJ hx (by positivity) (hh n m hnm α β)⟩

end Corner.CenterBlocks
