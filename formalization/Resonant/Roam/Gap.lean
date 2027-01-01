module
public import Resonant.Roam.View

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

open Flatten

def gap (P : ι → Data N) (a : ι → E N) (h : ι → ℝ) :=
  sample a h (fun i => (h i)⁻¹) (fun i => (P i).q)

lemma View.gap_jets (V : View l P d a h y) : BoundedJets l (gap P a h) := by
  refine V.window.oscillation ⟨1,?_⟩ ⟨0,?_⟩
  · exact V.pos.mono fun i hi => by simp [hi.ne']
  · exact V.center.mono fun i hi => by simp [hi.2]

lemma View.gap_fd (V : View U P d a h y) (x v : E N) :
    Flatten.D (limF U (gap P a h)) v x = fderiv ℝ d.q y v := by
  have hj := V.gap_jets
  rw [hj.direction]
  obtain ⟨Φ,Ψ,H⟩ := V.flow.charts
  have hn := track_gap H (a := fun i => a i+h i • x)
    ((V.inside ‖x‖).mono fun i hi => subset_closure (hi x le_rfl))
    (V.moved tendsto_const_nhds) V.base.1 1
  have ht := (ContinuousLinearMap.apply ℝ ℝ v : (E N →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hn.diff.value
  apply tendsto_nhds_unique ((hj.diff v).bdd.lim x)
  apply ht.congr'
  filter_upwards [V.pos] with i hi
  rw [gap,sample_diff]
  simp only [sample,zoom,diff,Flatten.D,Function.comp_def,inv_mul_cancel₀ hi.ne',one_mul]
  rfl

lemma View.gap_value (V : View U P d a h y) (x : E N) :
    limF U (gap P a h) x = fderiv ℝ d.q y x := by
  let g := limF U (gap P a h)
  let F := fderiv ℝ d.q y
  have hg : ContDiff ℝ ∞ g := (V.gap_jets).smooth
  have hz : g 0 = 0 := by
    apply tendsto_nhds_unique ((V.gap_jets).bdd.lim 0)
    exact tendsto_const_nhds.congr' (V.center.mono fun i hi => by simp [gap,sample,zoom,hi.2])
  have he (x) : fderiv ℝ (fun z => g z - F z) x = 0 := by
    rw [fderiv_fun_sub (hg.differentiable (by simp) x) F.differentiableAt,F.fderiv,sub_eq_zero]
    exact ContinuousLinearMap.ext fun v => V.gap_fd x v
  have ht := is_const_of_fderiv_eq_zero
    ((hg.differentiable (by simp)).sub F.differentiable) he x 0
  change g x - F x = g 0 - F 0 at ht
  rw [hz,map_zero,sub_zero] at ht
  exact sub_eq_zero.mp ht

lemma View.gap_line (V : View U P d a h y) (s : ℝ) :
    limF U (gap P a h) (s • d.normal y) = d.κ y * s := by
  rw [V.gap_value,direction_eq V.flow.geom V.base,map_smul,height_one (normal_norm V.flow.geom V.base),
    smul_eq_mul,mul_one]

lemma View.gap_tangent (V : View U P d a h y) (x v : E N) :
    Flatten.D (limF U (gap P a h)) (proj (d.normal y) v) x = 0 := by
  rw [V.gap_fd,direction_eq V.flow.geom V.base,height_proj (normal_norm V.flow.geom V.base),mul_zero]

end Corner.Roam
