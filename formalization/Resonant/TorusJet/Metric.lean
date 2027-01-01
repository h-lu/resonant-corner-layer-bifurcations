module
public import Resonant.ShapeGraph.Block
public import Resonant.NormalODE.Scaled
public import Resonant.Moments.Polynomial

@[expose] public noncomputable section
namespace Corner.TorusJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open NormalODE
variable {K : Set ℝ} {W : ShapeJets} {P : Revolution} {Y : ℝ → Cylinder} {w : Line}
  {z : ℝ} {p : ℝ × ℝ}


lemma dx_smooth (hF : ContDiffAt ℝ ∞ (Function.uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => deriv (F q.1) q.2) p := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun q : ℝ × ℝ => F q.1)) (p,p.2) :=
    hF.comp (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1,y.2)) (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.fderiv contDiffAt_snd (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma metric (hm : Strip.Frame M) (s x : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => M.b (p.1*s) p.2) (0,x) ∧
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => M.a p.2 * M.c (p.1*s) p.2 / M.ρ) (0,x) := by
  have h := hm.cs (p := (0*s,x)) (by simp [hm.zero_c])
  have hc := h.comp (f := fun p : ℝ × ℝ => (p.1*s,p.2)) (0,x)
    ((contDiffAt_fst.mul contDiffAt_const).prodMk contDiffAt_snd)
  exact ⟨hm.bs.contDiffAt.comp (f := fun p : ℝ × ℝ => (p.1*s,p.2)) _
      ((contDiffAt_fst.mul contDiffAt_const).prodMk contDiffAt_snd),
    (((hm.sm.comp contDiff_snd).contDiffAt).mul hc).div_const _⟩

lemma radial (hm : Strip.Frame M) (x : ℝ) : ContDiffAt ℝ ∞ (radialVolume M x) 0 :=
  ((hm.cs (p := (0,x)) (by simp [hm.zero_c])).mul hm.bs.contDiffAt).comp
    (f := fun r => (r,x)) _ (contDiffAt_id.prodMk contDiffAt_const)

lemma curvature (hm : Strip.Frame M) (x : ℝ) :
    ContDiffAt ℝ ∞ (meanCurvature M x) 0 := by
  have hs := radial hm x
  have hd : ContDiffAt ℝ ∞ (deriv (radialVolume M x)) 0 :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact hd.div hs (by simp [radialVolume,hm.zero_c,Strip.Frame.zero_b,(hm.pos x).ne'])

lemma tangential (hm : Strip.Frame M) (s : ℝ)
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (0,x)) :
    ContDiffAt ℝ ∞ (fun h => parallelLap M (h*s) (F h) x) 0 := by
  obtain ⟨hb,hc⟩ := metric hm s x
  have hp : M.a x * M.c (0*s) x / M.ρ ≠ 0 := by simp [hm.zero_c,hm.rho.ne',(hm.pos x).ne']
  have hg : M.b (0*s) x ≠ 0 := by simp [Strip.Frame.zero_b,(hm.pos x).ne']
  let G := fun h y => M.b (h*s) y * deriv (F h) y / (M.a y * M.c (h*s) y / M.ρ)
  have hd : ContDiffAt ℝ ∞ (Function.uncurry G) (0,x) :=
    (hb.mul (dx_smooth hF)).div hc hp
  exact ((dx_smooth hd).div (hc.mul hb) (mul_ne_zero hp hg)).comp (f := fun h => (h,x)) _
    (contDiffAt_id.prodMk contDiffAt_const)


end Corner.TorusJet
