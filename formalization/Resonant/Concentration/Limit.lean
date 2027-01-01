module
public import Resonant.Concentration.Blowup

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

lemma Blowup.one : limF 𝓕 (magnify b₀ X H ψ) w₀ = 1 := by
  apply tendsto_nhds_unique (P.jets.tend tendsto_id P.center)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [P.chosen,P.view.pos] with i hi hh
  simp only [magnify,Zoom.sample,zoom,id_eq,back hh,inv_mul_cancel₀ hi.value]

lemma Blowup.growth (z : E N) :
    |limF 𝓕 (magnify b₀ X H ψ) z| ≤ M * price (z-w₀) := by
  apply le_of_tendsto_of_tendsto (P.jets.bdd.lim z).abs
    (((price_cont.tendsto _).comp
      ((tendsto_const_nhds (x := z)).sub P.center)).const_mul M)
  exact (P.sizes ‖z‖).mono fun _ hz => hz z le_rfl

lemma Blowup.trace_growth :
    PolynomialGrowth (Zoom.trace (d.normal y) (limF 𝓕 (magnify b₀ X H ψ))) := by
  have hp := price_pos (-w₀)
  have hM := P.pos
  have hk := cost_pos N 1
  refine ⟨M * cost N 1 * price (-w₀),by positivity,2*(N+1),fun s => ?_⟩
  have he : price (s • d.normal y) ≤ (1+|s|)^(2*(N+1)) := by
    rw [price,cost,norm_smul,Real.norm_eq_abs,normal_norm P.geom P.view.base,mul_one,
      pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg s]) _
  refine (P.growth _).trans ?_
  rw [sub_eq_add_neg,add_comm]
  refine (mul_le_mul_of_nonneg_left ((price_add ..).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) hM.le).trans_eq ?_
  ring

lemma Blowup.trace_lap (z : ℝ) :
    Lap (limF 𝓕 (magnify b₀ X H ψ)) (z • d.normal y) =
      2*W₀ v d D y z * Zoom.trace (d.normal y) (limF 𝓕 (magnify b₀ X H ψ)) z := by
  let t := z • d.normal y
  have hk := P.view.ref_jets P.geom P.ref
  have hr := P.view.reference_trace P.geom P.ref hk z
  unfold Zoom.trace at hr ⊢
  apply tendsto_nhds_unique (P.jets.laplacian _)
  rw [two_mul,← hr]
  have hu := hk.bdd.lim t
  have he := (((hu.add hu).sub P.limit).mul (P.jets.bdd.lim t))
  rw [sub_zero] at he
  exact he.congr' ((P.equation ‖t‖).mono fun _ ht => (ht t le_rfl).symm)

end Corner.Concentration
