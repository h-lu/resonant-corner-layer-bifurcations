module
public import Resonant.Meridian.Operator

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


namespace Problem

variable (P : Problem S)

lemma invertible : P.R.IsInvertible := P.R.isInvertible_of_coercive P.pos (fun u => by
  rw [P.symmetry]; exact P.coercive u)

lemma cancel (u : graph S.A) : P.R.inverse (P.R u) = u :=
  P.invertible.inverse_apply_eq.mpr rfl

lemma inv_cancel (u : graph S.A) : P.R (P.R.inverse u) = u :=
  (P.invertible.inverse_apply_eq.mp rfl).symm

def solve : H →L[ℂ] graph S.A := P.R.inverse.comp (dual S)

def resolvent : H →L[ℂ] H := (J S.A).comp P.solve

lemma eval (y : H) : P.R (P.solve y) = dual S y := P.inv_cancel _

lemma weak (u : graph S.A) (y : H) : ⟪u,P.R (P.solve y)⟫_ℂ = ⟪J S.A u,y⟫_ℂ := by
  rw [P.eval,dual_pair]

lemma eval_resolvent (y : H) : P.resolvent y = J S.A (P.solve y) := rfl

lemma injective : Function.Injective P.resolvent := by
  intro y w h
  have he : P.solve y = P.solve w := J_injective S.L S.A h
  exact dual_injective S (by rw [← P.eval,← P.eval w,he])

lemma hermitian : P.resolvent.toLinearMap.IsSymmetric := by
  intro y w
  change ⟪J S.A (P.solve y),w⟫_ℂ = ⟪y,J S.A (P.solve w)⟫_ℂ
  rw [← P.weak,← P.symmetry,P.eval,dual_pair']

lemma small : IsCompactOperator P.resolvent := (compact S).comp_clm P.solve

lemma decomposition :
    ∃ (s : Set H) (e : HilbertBasis s ℂ H) (μ : s → ℂ), (∀ i, μ i ≠ 0) ∧
      ∀ i, P.resolvent (e i) = μ i • e i := by
  obtain ⟨s,e,μ,he,hn,hμ⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
    P.small P.hermitian (LinearMap.ker_eq_bot.mpr P.injective)
  exact ⟨s,e,μ,hn,by rw [he]; exact fun i => (hμ i).apply_eq_smul⟩

end Problem


end Corner.Meridian
