module
public import Resonant.ShellLevels.Projection

@[expose] public noncomputable section
namespace Corner.ShellLevels
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open Angular RadialGround RadialGap
variable {δ : ℝ} {κ : Line → ℝ}
namespace System
variable (S : System N h F V₀ δ)

lemma pairing (hf : UnitState N h L V₀ μ f) (hp : Solid l p) (hq : Solid l q)
    (h₁ : Same (shell N) F (angularLift f p)) (h₂ : Same (shell N) G (angularLift f q))
    (hN : 2 ≤ N) : Pairing (shell N) F G = br p q := by
  have he := lift_pair hN hf.cont hf.cont hp.reg.continuous.continuousOn
    hq.reg.continuous.continuousOn
  rw [hf.unit,one_mul] at he
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun shell_open.measurableSet
  intro x hx
  dsimp only
  rw [h₁ (subset_closure hx),h₂ (subset_closure hx)]

lemma upper (hN : 3 ≤ N) {e : Fin k → Field N} (hp : ∀ i, Solid l (e i))
    (he : ∀ i j, br (e i) (e j) = if i = j then 1 else 0) : k ≤ Homogeneous.dim N l := by
  let hcore := Homogeneous.innerCore hN l
  let : NormedAddCommGroup (Homogeneous.harmonics N l) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (Homogeneous.harmonics N l) := InnerProductSpace.ofCore hcore.toCore
  have ho : Orthonormal ℝ (fun i => (⟨e i,hp i⟩ : Homogeneous.harmonics N l)) :=
    orthonormal_iff_ite.mpr he
  simpa only [Fintype.card_fin,Homogeneous.dim] using ho.linearIndependent.fintype_card_le_finrank

theorem multiplicity (hl : S.val l < δ) :
    Count (shell N) h F {S.val l} (Homogeneous.dim N l) := by
  let B := Homogeneous.frame S.dimension l
  constructor
  · refine ⟨fun _ => S.val l,fun i => angularLift (S.state l) (B.vec i),?_,?_⟩
    · intro i
      exact ⟨rfl,S.mode (B.solid i) (by rw [B.orth,ite_eq_left rfl])⟩
    intro i j h
    rw [lift_pair S.dim (S.ground l).cont (S.ground l).cont
      (B.solid i).reg.continuous.continuousOn (B.solid j).reg.continuous.continuousOn,
      (S.ground l).unit,B.orth,ite_eq_right h,mul_zero]
  rintro k ⟨a,e,he,ho⟩
  have hmode (i) : Mode (shell N) h F (S.val l) (e i) := by
    rw [← show a i = S.val l from (he i).1]
    exact (he i).2
  choose p hp hi using fun i => S.representation hl (hmode i)
  apply upper S.dimension hp
  intro i j
  rw [← pairing (S.ground l).toUnitState (hp i) (hp j) (hi i) (hi j) S.dim]
  split
  · subst j
    exact (hmode i).2.1
  exact ho _ _ (by assumption)

end System


end Corner.ShellLevels
