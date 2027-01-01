module
public import Resonant.Lens.Differential

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


variable {F : Slow N ℝ}

def fast (F : Slow N ℝ) (A : ℝ) : Piece N :=
  fun a _ h x => F a x / h^A

def width (F : Slow N ℝ) (A : ℝ) (p : Probe M) :=
  p.h^A + |F p.a p.x|

lemma width_pos (F : Slow N ℝ) (A : ℝ) (p : Probe M) : 0 < width F A p :=
  add_pos_of_pos_of_nonneg (p.pow _) (abs_nonneg _)

/-- The ratio of the spatial step to the regularized size of the phase. -/
def Resolves (b : ι → Probe M) (L A : ℝ) (F : Slow N ℝ) :=
  ∃ C > 0, ∀ i, (b i).h^L / width F A (b i) ≤ C

lemma Resolves.direct (b : ι → Probe M) (F : Slow N ℝ) (h : A ≤ L) : Resolves b L A F :=
  ⟨1,one_pos,fun i => (div_le_one (width_pos ..)).mpr
    (((b i).anti h).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩

lemma Resolves.away (hL : 0 ≤ L) (h : ∃ c > 0, ∀ i, c ≤ |F (b i).a (b i).x|) :
    Resolves b L A F := by
  obtain ⟨c,hc,hb⟩ := h
  exact ⟨1/c,by positivity,fun i => div_le_div₀ one_pos.le ((b i).shrink hL) hc
    ((hb i).trans (le_add_of_nonneg_left ((b i).pow _).le))⟩

lemma tame_of_dir {a : ι → X} {U : ι → X → ℝ} [CompleteSpace X]
    (hs : ∀ i, ContDiffAt ℝ ∞ (U i) (a i))
    (hv : ∃ C > 0, ∀ i, ‖U i (a i)‖ ≤ C)
    (hd : ∀ e, Tame a (fun i z => fderiv ℝ (U i) z e)) : Tame a U := by
  refine ⟨hs,fun k => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hv
  | succ k =>
    simpa only [mul_one] using assemble (k := k) (w := fun _ => 1)
      (fun _ => one_pos) hs (fun e => by simpa only [mul_one] using (hd e).bound k)

lemma Resolves.normal (h : Resolves b L A F) (hL : 0 ≤ L)
    (hs : Seen (fun i => (b i).spot) F)
    (he : ∀ (c : Sample.Path N) t, F (c.run t) = F c.base) :
    Tame (fun _ : ι => (0:Box N))
      (fun i z => (b i).view L (fixedField F) z / width F A (b i)) := by
  have ha := (Cost.slow (b := b) hs hL).tame
  refine tame_of_dir (fun i => (ha.smooth i).div_const _) ⟨1,one_pos,fun i => ?_⟩ fun e => ?_
  · rw [Probe.view_zero,Real.norm_eq_abs,abs_div,abs_of_pos (width_pos ..),
      div_le_one (width_pos ..)]
    exact le_add_of_nonneg_left ((b i).pow _).le
  have hc : Tame (fun _ : ι => (0:Box N))
      (fun i _ => (b i).h^L / width F A (b i)) := by
    obtain ⟨C,hC,hb⟩ := h
    exact bounded_const ⟨C,hC,fun i => by
      rw [Real.norm_of_nonneg (div_pos ((b i).pow _) (width_pos ..)).le]; exact hb i⟩
  have hd := hs.diff.post (ContinuousLinearMap.apply ℝ ℝ e.2.2).contDiff
  refine (hc.mul (Cost.slow (b := b) hd hL).tame).congr fun i => ?_
  filter_upwards [(Cost.slow (b := b) hs hL).near i]
    with z hz
  let p := b i
  let x := p.x+p.h^L • z.2.2
  have hu : p.view L (fixedField F) = fun z => F p.c.base (p.x+p.h^L • z.2.2) := by
    ext
    simp [Probe.view,Probe.read,Probe.move,Probe.motion,fixedField,he]
  have hd' : DifferentiableAt ℝ (F p.c.base) x := by
    have hx : DifferentiableAt ℝ (F (p.c.run (p.t+z.2.1))) x :=
      hz.2.comp (f := fun y => (p.h*Real.exp z.1,p.t+z.2.1,y)) x
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
    rwa [he] at hx
  have hj := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)).comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))).const_smul (p.h^L)).const_add p.x
  have hdv := hd'.hasFDerivAt.comp z hj
  change fderiv ℝ (fun z => p.view L (fixedField F) z / width F A p) z e =
    p.h^L / width F A p * p.view L (fixedField _) z
  rw [hu]
  simp only [div_eq_mul_inv]
  refine (DFunLike.congr_fun (hdv.mul_const (width F A p)⁻¹).fderiv e).trans ?_
  simp [Probe.view,Probe.read,Probe.move,Probe.motion,fixedField,spatial,he,x]
  ring

end Corner.Lens
