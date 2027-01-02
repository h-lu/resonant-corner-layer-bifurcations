module
public import Resonant.NormalGraph.Implicit

@[expose] public noncomputable section
namespace Corner.NormalGraph
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Solution (Y : E m → E n → E n) (γ : E m → E n) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : ∀ j, Function.Periodic γ (EuclideanSpace.single j period)
  norm : ∀ t, ‖γ t‖ < r/4
  vanishes : ∀ t, Y t (γ t) = 0
  unique : ∀ t u, ‖u‖ ≤ r → Y t u = 0 → u = γ t

theorem solve (hf : ∀ t u, ‖u‖ ≤ r → ContDiffAt ℝ ∞ (Function.uncurry Y) (t,u))
    (hp : ∀ j, Function.Periodic Y (EuclideanSpace.single j period))
    (hs : ∀ t, NearZero.Stable (Y t) L r a) : ∃ γ, Solution Y γ r := by
  choose γ hn hz hu using fun t => (hs t).root
  have hm (t : E m) : ‖γ t‖ < r := by linarith [(hs t).radius,hn t]
  refine ⟨γ,contDiff_iff_contDiffAt.mpr fun t => ?_,?_,hn,hz,hu⟩
  · exact implicit (hf t _ (hm t).le) ((hs t).bij (hm t).le).1 hz (hm t) hu
  · intro j t
    apply hu t _ (hm _).le
    rw [← hp j t]
    exact hz _

end Corner.NormalGraph
