module
public import Resonant.Outside.Stable
public import Resonant.Outside.EnergyBound

/-! A single choice before quantification over the bounds of a layer. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}

structure Pair (d : Data N) (h c C D : ℝ) (U v : Field N) : Prop where
  upper : Upper d h c C U
  reg : ClassicalField d v
  nonneg : ∀ x ∈ d.closed, 0 ≤ v x
  solves : Solves d h (U-v)
  index : Count d h (U-v) (Iio 0) 1
  cost : cube d v ≤ D*h^(N+3)

lemma uniform_pair (hd : Geometry d) (hN : N ≤ 5) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∃ U v : Family N,
      ∀ᶠ h in 𝓝[>] (0:ℝ), Pair d h c C D (U h) (v h) := by
  obtain ⟨c,hc,C,hC,hu⟩ := upper_exists hd
  obtain ⟨D,hD,hE⟩ := energy_bound hd hN hC
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ U v, Pair d h c C D U v := by
    filter_upwards [hu,hE] with h hh hE
    obtain ⟨U,hU⟩ := hh
    obtain ⟨v,hv,hp,hs,hi,he⟩ := hE hU
    exact ⟨U,v,hU,hv,hp,hs,hi,he⟩
  choose! U v h using fun h (hh : ∃ U v, Pair d h c C D U v) => hh
  exact ⟨c,hc,C,hC,D,hD,U,v,he.mono h⟩

namespace Pair
variable (s : Pair d h c C D U v)
include s

lemma equation (hx : x ∈ d.Ω) :
    h^3 * Lap v x = v x ^ 2 + 2*((U-v) x - d.p x)*v x := by
  have h₁ := s.upper.solves.2.2 x hx
  have h₂ := s.solves.2.2 x hx
  unfold Corner.F Lap at h₁ h₂
  rw [(s.upper.classical.1 _ (subset_closure hx)).laplacian_sub
    (s.reg.1 _ (subset_closure hx)),Pi.sub_apply] at h₂
  rw [Lap,Pi.sub_apply]
  linarith

lemma dip (hd : Geometry d) : ∃ x ∈ d.Ω, (U-v) x < d.p x :=
  point_negative hd s.solves s.index

end Pair
end Corner.Outside
