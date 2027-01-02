module
public import Resonant.NormalODE.Uniform

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


open Tangential.LineForm

def pack (f : Line) : H := if h : MemLp f 2 volume then h.toLp f else 0

lemma pack_ae (h : MemLp f 2 volume) : ⇑(pack f) =ᵐ[volume] f := by
  rw [pack,dite_eq_left h]
  exact h.coeFn_toLp

def load (F : X → Line) (x : X) := pack (F x)

lemma Bound.ae (h : Bound O (-1) F) (hx : x ∈ O) :
    ⇑(load F x) =ᵐ[volume] F x := pack_ae (h.mem hx)

variable [FiniteDimensional ℝ X]

def loadDeriv (F : X → Line) (x : X) (h : ∀ e, MemLp (pd F e x) 2 volume) : X →L[ℝ] H :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun e => load (pd F e) x
    map_add' := by
      intro e w
      apply Lp.ext
      filter_upwards [pack_ae (h (e+w)), Lp.coeFn_add (load (pd F e) x) (load (pd F w) x),
        pack_ae (h e),pack_ae (h w)] with t hew ht he hw
      simp only [load] at ht ⊢
      rw [ht,hew,Pi.add_apply,he,hw]
      simp [pd]
    map_smul' := by
      intro r e
      apply Lp.ext
      filter_upwards [pack_ae (h (r • e)),Lp.coeFn_smul r (load (pd F e) x),pack_ae (h e)]
        with t hre ht he
      simp only [load,RingHom.id_apply] at ht ⊢
      rw [ht,hre,Pi.smul_apply,he]
      simp [pd] }

lemma Bound.hasFDeriv (h : Bound O (-1) F) (ho : IsOpen O) (hx : x ∈ O) :
    HasFDerivAt (load F) (loadDeriv F x (fun e => (h.dir e).mem hx)) x := by
  obtain ⟨C,hC,hb⟩ := h.error ho hx
  let g := pack major
  have hg : ⇑g =ᵐ[volume] major := pack_ae major_mem
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have hs : ∀ᶠ y in 𝓝 x, C * ‖y-x‖ * ‖g‖ < ε := by
    have ht : Continuous (fun y => C * ‖y-x‖ * ‖g‖) := by fun_prop
    exact ht.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [ho.eventually_mem hx,hb,hs] with y hy ht hε
  change ‖load F y - load F x - load (pd F (y-x)) x‖ ≤ ε * ‖y-x‖
  refine le_trans (b := (C * ‖y-x‖^2)*‖g‖) (Lp.norm_le_mul_norm_of_ae_le_mul ?_) ?_
  · filter_upwards [hg,h.ae hy,h.ae hx,(h.dir (y-x)).ae hx,
      Lp.coeFn_sub (load F y) (load F x),
      Lp.coeFn_sub (load F y - load F x) (load (pd F (y-x)) x)] with s h1 h2 h3 h4 h5 h6
    rw [h6,Pi.sub_apply,h5,Pi.sub_apply,h2,h3,h4,h1,Real.norm_eq_abs (major s),
      abs_of_pos (major_pos s)]
    exact ht s
  · exact le_trans (by ring_nf; exact le_rfl : _ ≤ C * ‖y-x‖ * ‖g‖ * ‖y-x‖)
      (mul_le_mul_of_nonneg_right hε.le (norm_nonneg _))

lemma Bound.load_pd (h : Bound O (-1) F) (ho : IsOpen O) (hx : x ∈ O) (e : X) :
    fderiv ℝ (load F) x e = load (pd F e) x :=
  DFunLike.congr_fun (h.hasFDeriv ho hx).fderiv e

lemma Bound.load_smooth (h : Bound O (-1) F) (ho : IsOpen O) :
    ContDiffOn ℝ ∞ (load F) O := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (h.hasFDeriv ho hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho,contDiffOn_clm_apply]
    refine ⟨fun x hx => (h.hasFDeriv ho hx).differentiableAt.differentiableWithinAt,by simp,
      fun e => (ih (h.dir e)).congr ?_⟩
    exact fun x hx => h.load_pd ho hx e

end Corner.NormalODE
