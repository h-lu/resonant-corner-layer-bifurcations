module
public import Resonant.PairAxes.Frame

@[expose] public noncomputable section
namespace Corner.PairAxes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open CircleFrame
variable {z : E k} {u₁ u₂ : E m} {v₁ v₂ : E n}
open CenterRank HarmonicBlock
variable {D₀ : Cylinder} {ν₀ : Normal} {L₀ : Levels} {ψ : Traveling}
    {T : Fin 4 → Packet 1} {h : ℝ} {I : Set ℝ} {α β : ℂ}

abbrev Two := Axes 4 2 2
abbrev Three := Axes 3 1 2
abbrev PairLines := Axes 2 1 1

instance : Inhabited Two := ⟨standard 2 2⟩

lemma build (J : E 4 →ₗ[ℝ] E 2 × E 2)
    (he : ∀ x, ‖x‖^2 = ‖(J x).1‖^2 + ‖(J x).2‖^2) :
    ∃ D : Two, ∀ x, D.fst x = (J x).1 ∧ D.snd x = (J x).2 := by
  have hi : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := he x
    simp [hx] at h
    exact h
  have hb : Function.Bijective J := ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := J) (by simp [E,Module.finrank_prod])).mp hi⟩
  exact ⟨⟨(LinearEquiv.ofBijective J hb).toContinuousLinearEquiv,he⟩,fun _ => ⟨rfl,rfl⟩⟩

def Associated (D : Two) (T : Fin 4 → Packet 1) (m : ℕ) (ξ : Wave) :=
  ∀ x : E 4, ∃ α β, packetSum T x = two (0:Fin 1) m ξ (α,β) ∧
    ‖D.fst x‖^2 = 2*‖α‖^2 ∧ ‖D.snd x‖^2 = 2*‖β‖^2

theorem axes (R : CenterRank.Selected ν₀ D₀ L₀ ψ h n m I) (hm : 0 < m)
    (he : MFrame ν₀ (single D₀) h I T) :
    ∃ D : Two, Associated D T m (ψ h n m) := by
  obtain ⟨F,hF⟩ := frame R hm he
  have hh (x : E 4) : ‖x‖^2 = ‖(spread F x).1‖^2 + ‖(spread F x).2‖^2 := by
    change ‖x‖^2 = ‖Real.sqrt 2 • plane (F x).1‖^2 + ‖Real.sqrt 2 • plane (F x).2‖^2
    rw [spread_size,spread_size,← mul_add]
    exact (hF x).2
  obtain ⟨D,hD⟩ := build _ hh
  exact ⟨D,fun x => ⟨_,_,(hF x).1,((congrArg (fun p => ‖p‖^2) (hD x).1).trans
    (spread_size (F x).1)),(congrArg (fun p => ‖p‖^2) (hD x).2).trans
    (spread_size (F x).2)⟩⟩

end Corner.PairAxes
