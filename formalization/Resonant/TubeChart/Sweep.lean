module
public import Resonant.TubeChart.Winding

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


def sweep (M : Cylinder) (g : Placement) (p : Slot) :=
  g (spin p.2.2 (line M p.1 p.2.1))

lemma rigid (g : Placement) (u : E 3) : g u = g.linearIsometryEquiv u + g 0 := by
  simpa using g.map_vadd (0:E 3) u

lemma motion {F : ℝ → E 3} {v : E 3} (g : Placement) (hf : HasDerivAt F v x) :
    HasDerivAt (fun t => g (F t)) (g.linearIsometryEquiv v) x := by
  conv => enter [1,t]; rw [rigid g]
  exact (g.linearIsometryEquiv.hasFDerivAt.comp_hasDerivAt x hf).add_const _

lemma sweep_eq (M : Cylinder) (g : Placement) (p : Slot) :
    sweep M g p = g (spin p.2.2 (M.γ p.2.1)) +
      p.1 • g.linearIsometryEquiv (spin p.2.2 (M.n p.2.1)) := by
  rw [sweep,line,map_add,map_smul,add_comm,add_comm (g _)]
  simpa only [vadd_eq_add,map_smul] using
    g.map_vadd (spin p.2.2 (M.γ p.2.1)) (p.1 • spin p.2.2 (M.n p.2.1))

lemma sweep_smooth (H : Profile M) (g : Placement) : ContDiff ℝ ∞ (sweep M g) := by
  unfold sweep
  conv => arg 3; ext p; rw [rigid g]
  exact (g.linearIsometryEquiv.contDiff.comp (spin_smooth H.smooth)).add contDiff_const

lemma sweep_R (H : Profile M) (g : Placement) (p : Slot) :
    D R (sweep M g) p = g.linearIsometryEquiv (spin p.2.2 (M.n p.2.1)) :=
  (OrthogonalTube.rad ((sweep_smooth H g).differentiable (by simp) p)).unique
    (motion g ((spin p.2.2).hasFDerivAt.comp_hasDerivAt _ (dr M p.1 p.2.1)))

lemma sweep_T (H : Profile M) (g : Placement) (p : Slot) :
    D T (sweep M g) p = g.linearIsometryEquiv (spin p.2.2 (slope M p.1 p.2.1)) :=
  (OrthogonalTube.tan ((sweep_smooth H g).differentiable (by simp) p)).unique
    (motion g ((spin p.2.2).hasFDerivAt.comp_hasDerivAt _ (H.dt p.1 p.2.1)))

lemma sweep_P (H : Revolved f ρ M) (g : Placement) (p : Slot) :
    D OrthogonalTube.P (sweep M g) p = g.linearIsometryEquiv (orbit p.2.2 (M.b p.1 p.2.1)) := by
  have he : M.b p.1 p.2.1 = line M p.1 p.2.1 0 := by
    simp [Cylinder.b,H.toroidal,H.major,line]
  rw [he]
  exact (ang ((sweep_smooth H.toProfile g).differentiable (by simp) p)).unique
    (motion g (spin_d (line M p.1 p.2.1) p.2.2))

lemma sweep_regular (H : Revolved f ρ M) (g : Placement)
    (hb : 0 < M.b p.1 p.2.1) (hc : 0 < M.c p.1 p.2.1) :
    OrthogonalTube.Regular M (sweep M g) p := by
  unfold OrthogonalTube.Regular
  rw [sweep_R H.toProfile,sweep_T H.toProfile,sweep_P H]
  refine ⟨by simp [H.toroidal],CylinderOp.speed_pos H.toFrame hc,hb,?_,?_,?_,?_,?_,?_⟩
  · rw [LinearIsometryEquiv.inner_map_map,spin_inner,real_inner_self_eq_norm_sq,H.unit,one_pow]
  · rw [LinearIsometryEquiv.inner_map_map,spin_inner,H.square]
    rfl
  · rw [LinearIsometryEquiv.inner_map_map,orbit_inner,H.toroidal,ite_eq_left rfl]
    rfl
  · rw [LinearIsometryEquiv.inner_map_map,spin_inner,H.perp]
  · rw [LinearIsometryEquiv.inner_map_map,orbit_perp]
  · rw [LinearIsometryEquiv.inner_map_map,orbit_perp]


end Corner.TubeChart
