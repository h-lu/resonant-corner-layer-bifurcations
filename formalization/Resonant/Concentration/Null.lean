module
public import Resonant.Concentration.Flat
public import Resonant.NormalODE.Scaled

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}
open Zoom Flatten
variable {ι : Type} {𝓕 : Ultrafilter ι} {b₀ X : ι → E N}
    {H eig : ι → ℝ} {ψ : ι → Field N} {w₀ : E N}
variable (P : Blowup 𝓕 d v D U T b₀ X H eig ψ y w₀ M R L)
include P

lemma Blowup.impossible (hv : Calibrated v) (hD : Label d D) : False := by
  let F := limF 𝓕 (magnify b₀ X H ψ)
  let W := Zoom.trace (d.normal y) F
  let V := if y ∈ D then v.lower else v.upper
  let r := d.κ y ^ (1/3:ℝ)
  have hV : Matched V ∧ NormalODE.RegularShift V 0 := by
    unfold V
    split
    · exact ⟨hv.lower,hv.no_zero⟩
    exact ⟨hv.upper,NormalODE.upper_regular hv⟩
  obtain ⟨hr,he,_⟩ := root_laws (P.geom.positive _ P.view.base)
  have hs : ContDiff ℝ 2 W := (trace_smooth P.jets.smooth _).of_le (by simp)
  have heq : W₀ v d D y = NormalODE.scaled V r := by
    rw [W_value P.geom hD P.view.base,← he]
    rfl
  have ht (t) : Corner.A (NormalODE.scaled V r) W t = (0 : Line) t := by
    rw [Corner.A,← heq,← P.flat.lap (normal_norm P.geom P.view.base) P.jets.smooth,P.trace_lap]
    exact neg_add_cancel _
  have hz : W = (0 : Line) := NormalODE.solve_tilt hr hV.1 hV.2 hs P.trace_growth ht
    contDiff_const ⟨1,one_pos,0,by simp⟩ (by
      intro t
      simp [Corner.A])
  have hk : F w₀ = W (height (d.normal y) w₀) := P.flat.rep P.jets.smooth w₀
  rw [hz,Pi.zero_apply] at hk
  exact one_ne_zero (P.one.symm.trans hk)

end Corner.Concentration
