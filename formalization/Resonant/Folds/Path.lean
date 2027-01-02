module
public import Resonant.Folds.Border

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


structure Arc (z : X B) (a : ℝ) (u v : X B) where
  lam : ℝ → ℝ
  state : ℝ → X B
  mode : ℝ → X B
  value : ℝ → ℝ
  base : lam 0 = a ∧ state 0 = u ∧ mode 0 = v ∧ value 0 = 0
  local_eq : ∀ᶠ t in 𝓝 (0:ℝ), 0 < lam t ∧
    ContDiffAt ℝ ∞ lam t ∧ ContDiffAt ℝ ∞ state t ∧ ContDiffAt ℝ ∞ mode t ∧
    ContDiffAt ℝ ∞ value t ∧
    pair B (mode t) (mode t) = 1 ∧ eqn (lam t) (state t) z = 0 ∧
    L (lam t) (state t) (mode t) = value t • S B (mode t) ∧
    pair B v (state t-u) = t

lemma reg.arc (hp : reg z (a,u,v)) : Nonempty (Arc z a u v) := by
  have hz : border z u v ((a,u,v),0) = 0 := by
    have h : aug z (a,u,v) = 0 := hp.1.2
    simp [border,h]
  obtain ⟨G,hG,h,_⟩ := smooth_inverse (border_smooth z u v) hz hp.border_inv
  let γ := fun t : ℝ => G (0,t)
  have hγ : γ 0 = ((a,u,v),0) := hG
  have ht : Tendsto (fun t : ℝ => ((0:Y B),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hc : ContinuousAt γ 0 := h.self_of_nhds.1.continuousAt.tendsto.comp ht
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (γ t).1.1 :=
    hc.fst.fst.eventually (lt_mem_nhds (show 0 < (γ 0).1.1 by rw [hγ]; exact hp.1.pos))
  refine ⟨fun t => (γ t).1.1,fun t => (γ t).1.2.1,fun t => (γ t).1.2.2,
    fun t => (γ t).2,by simp [hγ],?_⟩
  filter_upwards [hn,ht.eventually h] with t hpos hs
  have hs' : ContDiffAt ℝ ∞ γ t :=
    hs.1.comp t (show ContDiffAt ℝ ∞ (fun t : ℝ => ((0:Y B),t)) t from
      contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hpos,hs'.fst.fst,hs'.fst.snd.fst,hs'.fst.snd.snd,hs'.snd,
    (border_eq z u v (γ t) t).mp hs.2⟩

namespace Arc
variable (c : Arc z a u v)

@[simp] lemma lam0 : c.lam 0 = a := c.base.1
@[simp] lemma state0 : c.state 0 = u := c.base.2.1
@[simp] lemma mode0 : c.mode 0 = v := c.base.2.2.1
@[simp] lemma value0 : c.value 0 = 0 := c.base.2.2.2

lemma lam_smooth : ContDiffAt ℝ ∞ c.lam 0 := c.local_eq.self_of_nhds.2.1
lemma state_smooth : ContDiffAt ℝ ∞ c.state 0 := c.local_eq.self_of_nhds.2.2.1
lemma mode_smooth : ContDiffAt ℝ ∞ c.mode 0 := c.local_eq.self_of_nhds.2.2.2.1
lemma value_smooth : ContDiffAt ℝ ∞ c.value 0 := c.local_eq.self_of_nhds.2.2.2.2.1
lemma lam_pos : ∀ᶠ t in 𝓝 0, 0 < c.lam t := c.local_eq.mono fun _ h => h.1
lemma norm_eq : ∀ᶠ t in 𝓝 0, pair B (c.mode t) (c.mode t) = 1 :=
  c.local_eq.mono fun _ h => h.2.2.2.2.2.1
lemma sol : ∀ᶠ t in 𝓝 0, eqn (c.lam t) (c.state t) z = 0 :=
  c.local_eq.mono fun _ h => h.2.2.2.2.2.2.1
lemma eig : ∀ᶠ t in 𝓝 0, L (c.lam t) (c.state t) (c.mode t) = c.value t • S B (c.mode t) :=
  c.local_eq.mono fun _ h => h.2.2.2.2.2.2.2.1
lemma proj : ∀ᶠ t in 𝓝 0, pair B v (c.state t-u) = t :=
  c.local_eq.mono fun _ h => h.2.2.2.2.2.2.2.2

lemma tend_lam : Tendsto c.lam (𝓝 0) (𝓝 a) := by
  simpa only [c.lam0] using c.lam_smooth.continuousAt.tendsto
lemma tend_state : Tendsto c.state (𝓝 0) (𝓝 u) := by
  simpa only [c.state0] using c.state_smooth.continuousAt.tendsto
lemma tend_value : Tendsto c.value (𝓝 0) (𝓝 0) := by
  simpa only [c.value0] using c.value_smooth.continuousAt.tendsto

end Arc


end Corner.Folds

