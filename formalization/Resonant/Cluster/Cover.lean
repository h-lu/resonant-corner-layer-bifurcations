module
public import Resonant.Cluster.RealChart
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {R R' L L₀ : ℝ}

def Covers (β : Weight B) (T : Frame B k) (s : ℝ) (P₀ : System B k) (r R ε : ℝ) :=
  ∀ w : X B, ‖w‖ ≤ ε →
    let ξ := take β T s w
    ‖ξ‖ ≤ R ∧ (w + P₀.inv (P₀.error + w^2) = P₀.frame ξ → P₀.wR r ξ = w)

lemma diff_size (hh : 0 < h) (hε : 0 ≤ ε) (hf : SupLE B.d (f - U h) (h*ε))
    (hw : Realizes B (Reduce.diff U h f) w) : ‖w‖ ≤ ε := by
  apply (ContinuousMap.norm_le _ hε).mpr
  intro y
  rw [← hw y,Real.norm_eq_abs,Reduce.diff,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,
    abs_of_pos hh,inv_mul_le_iff₀ hh]
  exact hf y y.2

lemma AtSystem.back (H : AtSystem β U c h u p I T D a s P₀)
    (hf : Solves B.d h f) (hw : Realizes B (Reduce.diff U h f) w) :
    Acts h u w (-(p+w^2)) := by
  obtain ⟨A⟩ := resolution B hf.1 H.reg
  have he : A.base = u := ContinuousMap.ext H.base
  rw [← he]
  exact (compatible H.err (diff_classical hf H.reg) hw).mp (diff_solves hf)

lemma AtChart.recovers (H : AtChart β U c h u p I T D a s A₀ t R)
    (hR : R' < R) (hε : 0 ≤ ε)
    (hc : Covers β T s (A₀.sys t) A₀.scale R' ε)
    (hf : Solves B.d h f) (hb : SupLE B.d (f - U h) (h*ε)) :
    ∃ ξ : E k, ‖ξ‖ ≤ R' ∧ A₀.chart.G t ξ = 0 ∧ Same B.d f (lift U h (A₀.chart.w t ξ)) := by
  let w := res B (classical_cont (diff_classical hf H.data.reg))
  have hw : Realizes B (Reduce.diff U h f) w := fun _ => rfl
  have hcov := hc w (diff_size hf.1 hε hb hw)
  have hg := system_back (r := A₀.scale) H.data.selected.gap H.data.nz H.data.eq (H.data.back hf hw)
  have he := hcov.2 hg.1
  have hx := hcov.1.trans_lt hR
  refine ⟨_,hcov.1,hg.2 (H.presented.real _ hx) he,?_⟩
  have hr := (H.wave hx).2
  rw [he] at hr
  simpa only [lift_diff U hf.1] using lift_same (hw.eq hr) U h

lemma AtChart.clusterSlice (H : AtChart β U c h u p I T D a s A₀ t R)
    (hH : 0 < b) (hR : b^L < R)
    (hc : Covers β T s (A₀.sys t) A₀.scale (b^L) (b^(L+L₀))) :
    ClusterSlice B.d U β.field c b h t L L₀ I A₀.chart := by
  obtain ⟨m,hm⟩ := H.data.selected.off H.data.positive
  refine ⟨H.data.frame H.basis,H.spatial,
    fun _ hf hb => H.recovers hR (Real.rpow_pos_of_pos hH _).le hc hf hb,m,hm,?_⟩
  exact fun _ hx => ⟨H.equation (hx.trans_lt hR),H.inertia (hx.trans_lt hR) hm⟩


end Corner.Cluster
