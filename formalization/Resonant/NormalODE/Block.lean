module
public import Resonant.NormalODE.ParamJet
public import Resonant.NormalODE.Algebra
public import Corner.Tools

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


lemma frame_congr (d : Data N) {g h : Field N} (he : g =ᶠ[𝓝 y] h)
    (v : Fin i → E N) : frame d g i y v = frame d h i y v := by
  induction i generalizing y with
  | zero => exact he.eq_of_nhds
  | succ i ih =>
    rw [frame_succ,frame_succ]
    refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    apply DFunLike.congr_fun
    apply EventuallyEq.fderiv_eq
    exact he.eventuallyEq_nhds.mono fun _ h => ih h _

def block (d : Data N) (v : Fin i → E N) (F : E N × X → Line) (z : E N × X) (s : ℝ) :=
  entry d v (fun p => F p s) z

lemma block_reg (v : Fin i → E N) (hn : ContDiffAt ℝ ∞ d.normal y)
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) ((y,a),s)) :
    ContDiffAt ℝ ∞ (Function.uncurry (block d v F)) ((y,a),s) := by
  let p := fun z : E N × X × ℝ => ((z.1,z.2.1),z.2.2)
  let q := fun z : (E N × X) × ℝ => (z.1.1,z.1.2,z.2)
  have ht : ContDiffAt ℝ ∞ (Function.uncurry F ∘ p) (y,a,s) :=
    h.comp (f := p) (y,a,s)
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  exact (entry_inf v hn ht).comp (f := q) ((y,a),s)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma block_diff (v : Fin i → E N) (w : Fin l → X) (e : X) (j : ℕ)
    (hn : ContDiffAt ℝ ∞ d.normal y)
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) ((y,a),s)) :
    fderiv ℝ (fun c => block d v (rd (pj F w) j) (y,c) s) a e =
      block d v (rd (pj F (Fin.cons e w)) j) (y,a) s := by
  have hF : ContDiffAt ℝ (↑(j+(i+1)+l)) (Function.uncurry F) ((y,a),s) :=
    h.of_le (by generalize j+(i+1)+l = n; simp)
  have hG := rd_reg j (i+1) (G := pj F w) (a := (y,a)) (s := s)
    (pj_reg w (by rw [← Nat.cast_add]; exact hF))
  refine (entry_diff (u := fun z => rd (pj F w) j z s) v e
    (hn.of_le (by simp)) (hG.comp (f := fun z => (z,s)) (y,a)
    (contDiffAt_id.prodMk contDiffAt_const))).trans ?_
  apply frame_congr
  have ht : ContDiffAt ℝ (↑(j+1+l)) (Function.uncurry F) ((y,a),s) :=
    h.of_le (by generalize j+1+l = n; simp)
  filter_upwards [((continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds
    continuousAt_const).eventually
      (ht.eventually (by generalize j+1+l = n; simp))] with z hz
  exact pj_rd_cons w e hz

lemma block_norm (i j : ℕ) (w : Fin l → X) (hn : ContDiffAt ℝ ∞ d.normal y)
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) ((y,a),s)) :
    ParamMixed d F i j l (y,a) s w = Real.sqrt (∑ I : Fin i → Fin N,
      (block d (axes I) (rd (pj F w) j) (y,a) s)^2) := by
  have ht := rd_reg j i (G := pj F w) (a := (y,a)) (s := s) (pj_reg w
    (h.of_le (by rw [← Nat.cast_add]; generalize j+i+l = n; simp)))
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => congrArg (·^2) ?_)
  exact frame_cov (axes I) (hn.of_le (by simp))
    (ht.comp (f := fun x => ((x,a),s)) y
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const))

end Corner.NormalODE
