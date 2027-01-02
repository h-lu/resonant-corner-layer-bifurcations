module
public import Resonant.NormalODE.Block

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}
    {O K P : Set (E N × X)} {z : E N × X} {σ t : ℝ} {m : ℤ} {π : E N → E N}


def foot (π : E N → E N) (z : E N × X) := (π z.1,z.2)

structure Retract (d : Data N) (π : E N → E N) (O P : Set (E N × X)) : Prop where
  op : IsOpen P
  lands : MapsTo (foot π) P (overSurface d O)
  smooth : ∀ z ∈ P, ContDiffAt ℝ ∞ π z.1
  normal : ∀ z ∈ P, ContDiffAt ℝ ∞ d.normal (π z.1)
  tangent : ∀ z ∈ P, ∀ e, project d (π z.1) (fderiv ℝ π z.1 e) = fderiv ℝ π z.1 e

lemma Retract.base (h : Retract d π O P) (hz : z ∈ P) :
    ContDiffAt ℝ ∞ (foot π : E N × X → E N × X) z :=
  ((h.smooth z hz).comp (f := Prod.fst) z contDiffAt_fst).prodMk contDiffAt_snd

lemma Retract.reg (h : Retract d π O P) (hf : Reg (overSurface d O) F) :
    Reg P (F ∘ foot π) :=
  fun z hz s => (hf _ (h.lands hz) s).comp
    (f := fun p : (E N × X) × ℝ => (foot π p.1,p.2)) (z,s)
    (((h.base hz).comp (f := Prod.fst) (z,s) contDiffAt_fst).prodMk contDiffAt_snd)

def liftBlock (d : Data N) (π : E N → E N) (v : Fin i → E N)
    (F : E N × X → Line) := block d v F ∘ foot π

lemma Retract.blocks (h : Retract d π O P) (hf : Reg (overSurface d O) F)
    (v : Fin i → E N) : Reg P (liftBlock d π v F) :=
  fun z hz s => (block_reg v (h.normal _ hz) (hf _ (h.lands hz) s)).comp
    (f := fun p : (E N × X) × ℝ => (foot π p.1,p.2)) (z,s)
    (((h.base hz).comp (f := Prod.fst) (z,s) contDiffAt_fst).prodMk contDiffAt_snd)

def wtDiff (d : Data N) (π : E N → E N) (v : Fin i → E N) (J : Fin i → Fin N)
    (e : E N) (z : E N × X) := fderiv ℝ (wt d v J) (π z.1) (fderiv ℝ π z.1 e)

def footDiff (π : E N → E N) (b : Fin N) (e : E N) (z : E N × X) :=
  fderiv ℝ π z.1 e b

lemma Retract.wt_smooth_at (h : Retract d π O P) (v : Fin i → E N) (J : Fin i → Fin N)
    (e : E N) (hz : z ∈ P) : ContDiffAt ℝ ∞ (wtDiff d π v J e) z := by
  have ht := h.smooth _ hz
  exact ((((wt_smooth (h.normal _ hz) v J).fderiv_right (by simp)).comp _ ht).clm_apply
    ((ht.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := e)))).comp
      (f := Prod.fst) z contDiffAt_fst

lemma Retract.foot_smooth_at (h : Retract d π O P) (b : Fin N) (e : E N)
    (hz : z ∈ P) : ContDiffAt ℝ ∞ (footDiff π b e) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt.comp z
    ((((h.smooth _ hz).fderiv_right (by simp)).clm_apply (contDiffAt_const (c := e))).comp
      (f := Prod.fst) z contDiffAt_fst)

lemma Retract.tangent_rule (h : Retract d π O P) (hf : Reg (overSurface d O) F)
    (v : Fin i → E N) (e : E N) : EqOn (pd (liftBlock d π v F) (e,0))
    ((∑ J, coeff (wtDiff d π v J e) * liftBlock d π (axes J) F) +
      ∑ b, coeff (footDiff π b e) * liftBlock d π (Fin.cons (axis b) v) F) P := by
  rintro ⟨x,a⟩ hz
  ext t
  have hg : ContDiffAt ℝ ∞ (fun y => F (y,a) t) (π x) :=
    (hf.at_s (h.lands hz) t).comp (f := fun y => (y,a)) _
      (contDiffAt_id.prodMk contDiffAt_const)
  have H := frame_inf v (h.normal _ hz) hg
  have he := (H.differentiableAt (by simp)).hasFDerivAt.comp x
    ((h.smooth _ hz).differentiableAt (by simp)).hasFDerivAt
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
  exact (in_fst (((h.blocks hf v).at_s hz t).differentiableAt (by simp)) e).trans
    ((DFunLike.congr_fun he.fderiv e).trans
      (frame_tangent (h.normal _ hz) hg v (h.tangent _ hz e)))

lemma Retract.param_rule (h : Retract d π O P) (hf : Reg (overSurface d O) F)
    (v : Fin i → E N) (w : Fin l → X) (e : X) (j : ℕ) :
    EqOn (pd (liftBlock d π v (rd (pj F w) j)) (0,e))
      (liftBlock d π v (rd (pj F (Fin.cons e w)) j)) P := by
  rintro ⟨x,a⟩ hz
  ext t
  exact (in_snd (((h.blocks ((hf.pj w).line j) v).at_s hz t).differentiableAt
    (by simp)) e).trans (block_diff v w e j (h.normal _ hz) (hf _ (h.lands hz) t))

end Corner.NormalODE
