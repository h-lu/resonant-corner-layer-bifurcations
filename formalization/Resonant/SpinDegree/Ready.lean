module
public import Resonant.SpinDegree.Homotopy

@[expose] public noncomputable section
namespace Corner.SpinDegree
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open PairCubic PairAxes
variable {D : PairAxes.Two} {z : E 4} {x y : E 2} {B : ℝ} {A : Set ℝ}
  {α β : ℂ} {e : Fin 4 → Packet 1}

def Fits (v : Normal) (M : Cylinder) (ψ : Traveling) (h : ℝ) (n m : ℕ) (B C ε : ℝ) :=
  ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ∀ Q,
    RealQuartic v M h m (twoWave (ψ h n m) α β) Q → |Q-quartic B C α β| ≤ ε

lemma ready (H : CenterRank.Selected v M L ψ h n m A) (hm : 0 < m)
    (hB : 4*h^(9:ℝ) ≤ B) (hC : 4*h^(9:ℝ) ≤ |B+C|) (hε : 0 ≤ ε)
    (hf : Fits v M ψ h n m B C ε) : Ready v M h A ε := by
  obtain ⟨P⟩ := H.system
  obtain ⟨e,he,_⟩ := PacketFrame.basis P (H.two_count hm)
  obtain ⟨D,hd⟩ := PairAxes.axes H hm he
  refine ⟨4,e,energy D B C,he,alive D H.cc.valid.hp hB hC,?_⟩
  intro z hz J hJ
  obtain ⟨α,β,hz',hu,hv⟩ := hd z
  have hq := CenterBlocks.torus_fourth H hm he (Quartic.two H.cc.frame.1 α β) hz' hJ
  have hα : ‖α‖ ≤ 1 := by nlinarith [(D.bound₁ z).trans hz,norm_nonneg (D.fst z)]
  have hβ : ‖β‖ ≤ 1 := by nlinarith [(D.bound₂ z).trans hz,norm_nonneg (D.snd z)]
  have hh := hf α β hα hβ _ hq
  rw [← energy_eq hu hv,← mul_sub,abs_mul,abs_of_pos two_pos] at hh
  rw [(CenterBlocks.torus_coefficients H hm he hJ).1,abs_zero]
  exact ⟨hε,by linarith⟩

end Corner.SpinDegree
