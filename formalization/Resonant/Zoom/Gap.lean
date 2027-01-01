module
public import Resonant.Zoom.Window

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}



def gap (d : Data N) (a : ι → E N) (h : ι → ℝ) :=
  sample a h (fun i => (h i)⁻¹) (fun _ => d.q)

lemma direction_eq (hd : Geometry d) (hy : y ∈ d.surface) (v : E N) :
    fderiv ℝ d.q y v = d.κ y * height (d.normal y) v := by
  rw [height_eq,Data.normal,real_inner_smul_left,inner_gradient_left,
    mul_inv_cancel_left₀ (hd.positive _ hy).ne']

lemma View.gap_jets (V : View l d a h y) (hd : Geometry d) : BoundedJets l (gap d a h) := by
  refine (V.window hd).oscillation hd.gap_smooth ⟨1,?_⟩ ⟨0,?_⟩
  · exact V.pos.mono fun i hi => by simp [hi.ne']
  · exact V.center.mono fun i hi => by simp [hi.2]

lemma View.gap_fd (V : View U d a h y) (hd : Geometry d) (x v : E N) :
    D (limF U (gap d a h)) v x = fderiv ℝ d.q y v := by
  have hj := V.gap_jets hd
  rw [hj.direction]
  have ht : Tendsto (fun i => D d.q v (a i+h i • x)) U (𝓝 (D d.q v y)) :=
    (D_inf (hd.gap_smooth _ V.base.1) v).continuousAt.tendsto.comp (V.moved tendsto_const_nhds)
  apply tendsto_nhds_unique ((hj.diff v).bdd.lim x)
  apply ht.congr'
  filter_upwards [V.pos] with i hi
  rw [gap,sample_diff]
  simp only [sample,zoom,diff,inv_mul_cancel₀ hi.ne',one_mul]

lemma View.gap_value (V : View U d a h y) (hd : Geometry d) (x : E N) :
    limF U (gap d a h) x = fderiv ℝ d.q y x := by
  let g := limF U (gap d a h)
  let F := fderiv ℝ d.q y
  have hg : ContDiff ℝ ∞ g := (V.gap_jets hd).smooth
  have hz : g 0 = 0 := by
    apply tendsto_nhds_unique ((V.gap_jets hd).bdd.lim 0)
    exact tendsto_const_nhds.congr' (V.center.mono fun i hi => by simp [gap,sample,zoom,hi.2])
  have he (x) : fderiv ℝ (fun z => g z - F z) x = 0 := by
    rw [fderiv_fun_sub (hg.differentiable (by simp) x) F.differentiableAt,F.fderiv,sub_eq_zero]
    exact ContinuousLinearMap.ext fun v => V.gap_fd hd x v
  have ht := is_const_of_fderiv_eq_zero
    ((hg.differentiable (by simp)).sub F.differentiable) he x 0
  change g x - F x = g 0 - F 0 at ht
  rw [hz,map_zero,sub_zero] at ht
  exact sub_eq_zero.mp ht

lemma View.gap_line (V : View U d a h y) (hd : Geometry d) (s : ℝ) :
    limF U (gap d a h) (s • d.normal y) = d.κ y * s := by
  rw [V.gap_value hd,direction_eq hd V.base,map_smul,height_one (normal_norm hd V.base),
    smul_eq_mul,mul_one]

lemma View.gap_tangent (V : View U d a h y) (hd : Geometry d) (x v : E N) :
    D (limF U (gap d a h)) (proj (d.normal y) v) x = 0 := by
  rw [V.gap_fd hd,direction_eq hd V.base,height_proj (normal_norm hd V.base),mul_zero]

end Corner.Zoom

