module
public import Resonant.Zoom.Tensor

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}
variable {p q : ProjX N} {pᵢ : ι → ProjX N}
variable {z : ι → E N} {w : ι → Fin n → E N} {t : Fin n → E N}



def zoom (a : E N) (r : ℝ) (f : Field N) := fun y => f (a + r • y)
def plane (d : Data N) (a : E N) (r : ℝ) : ProjX N :=
  fun z => project d (a+r • z.1) z.2

lemma fd_mul (c : ℝ) (f : Field N) :
    fderiv ℝ (fun y => c*f y) x = c • fderiv ℝ f x := by
  change fderiv ℝ (c • f) x = _
  rw [fderiv_const_smul_field]; rfl

lemma fd_zoom (f : Field N) (x a : E N) (r : ℝ) :
    fderiv ℝ (zoom a r f) x = r • fderiv ℝ f (a+r • x) := by
  unfold zoom
  rw [fderiv_comp_smul (f := fun z => f (a+z)),fderiv_comp_add_left]

lemma D_zoom (f : Field N) (v a : E N) (r : ℝ) :
    D (zoom a r f) v = fun z => r*D f v (a+r • z) := by
  funext z; simp [D,fd_zoom]

lemma lap_zoom (f : Field N) (a x : E N) (r : ℝ)
    (hf : ContDiffAt ℝ 2 f (a+r • x)) :
    Lap (zoom a r f) x = r^2 * Lap f (a+r • x) := by
  have hg : ContDiffAt ℝ 2 (zoom a r f) x := hf.comp (f := fun z => a+r • z) x
    (by fun_prop)
  rw [lap_d hg,lap_d hf,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_zoom]
  change fderiv ℝ (fun z => r*zoom a r (D f (standard i)) z) x _ = _
  rw [fd_mul,fd_zoom,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]
  rfl

lemma ten_zoom (d : Data N) (a x : E N) (r c : ℝ) (f : Field N)
    (n : ℕ) (v : Fin n → E N) :
    ten (plane d a r) (fun z => c*zoom a r f z) n (x,v) =
      r^n*c*cov d f n (a+r • x) v := by
  induction n generalizing x with
  | zero => simp [ten,cov,zoom]
  | succ n ih =>
    simp only [ten,cov,ih,plane]
    rw [fd_mul,fderiv_comp_smul (f := fun y =>
        cov d f n (a+y) (fun i => project d (a+r • x) (v i.succ))),
      fderiv_comp_add_left (f := fun y => cov d f n y (fun i => project d (a+r • x) (v i.succ))),smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,pow_succ]
    ring

lemma ten_linear (d : Data N) (f : Field N) (c : ℝ) (n) (x : E N) (v : Fin n → E N) :
    cov d (fun z => c*f z) n x v = c * cov d f n x v := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [cov,ih,fd_mul,smul_apply,smul_eq_mul]

lemma germ_zoom {a : ι → E N} {r : ι → ℝ} {b : ℝ} (ha : Tendsto a l (𝓝 y))
    (hr : Tendsto r l (𝓝 b)) (hz : Tendsto z l (𝓝 x)) (n) :
    Germ l z x n (fun i w => a i + r i • w) (fun w => y+b • w) :=
  (Germ.const ha).add ((Germ.const hr).smul (Germ.id hz))

lemma projecting (hd : Geometry d) {a : ι → E N} {r : ι → ℝ}
    (ha : Tendsto a l (𝓝 y)) (hr : Tendsto r l (𝓝 0)) (hz : Tendsto z l (𝓝 x))
    (hy : y ∈ d.surface) (hS : ∀ᶠ i in l, a i + r i • z i ∈ d.surface) :
    Projecting l z x (fun i => plane d (a i) (r i)) (fun w => project d y w.2) := by
  intro v e he n
  have hi := Germ.id (n := n) (hz.prodMk_nhds he)
  have hl := hi.linear (ContinuousLinearMap.fst ℝ _ _)
  have hp := hi.linear (ContinuousLinearMap.snd ℝ _ _)
  have hk := ((hl.follow (germ_zoom ha hr hz n)).point hp)
  have hm (w v : E N) (hw : w ∈ d.surface) :
      ContDiffAt ℝ ∞ (Function.uncurry (project d)) (w,v) := by
    have hg : ContDiffAt ℝ ∞ (_root_.gradient d.q) w :=
      smooth_grad (k := ∞) ((hd.gap_smooth w hw.1).of_le (by simp))
    have hu : 0 < ‖_root_.gradient d.q w‖ := hd.positive w hw
    have hn : ContDiffAt ℝ ∞ d.normal w :=
      ((hg.norm ℝ (norm_pos_iff.mp hu)).inv hu.ne').smul hg
    have ht : ContDiffAt ℝ ∞ (fun z : E N × E N => d.normal z.1) (w,v) :=
      hn.comp (f := (Prod.fst : E N × E N → E N)) (w,v) contDiffAt_fst
    exact contDiffAt_snd.sub ((ht.inner ℝ contDiffAt_snd).smul ht)
  have hg := hk.follow (Germ.fixed (m₀ := Function.uncurry (project d)) hk.val
    (hS.mono fun i h => hm _ (v i) h) (hm _ e (by simpa)))
  exact hg.congr (Eventually.of_forall fun _ => EventuallyEq.rfl)
    (Eventually.of_forall fun w => by simp)

end Corner.Zoom

