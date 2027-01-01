module
public import Resonant.Lens.Overlap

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
variable {V : OuterPath.Sequence N} {W : Profile N}


def gapInverse : Piece N := fun a _ _ x => (2*|a.d.q x|)⁻¹

lemma exterior.inverse (h : exterior b) : Cost b 0 0 gapInverse := by
  have hh : Seen (fun i => (b i).spot) (fun a x => (2*|a.d.q x|)⁻¹) := by
    obtain ⟨c,hc,hg⟩ := M.lower_gap
    exact OuterPath.positive (g := fun t => (2*t)⁻¹) (abs_seen h).tame
      ⟨c,hc,fun i => hg _ (b i).spot.member _ (h i)⟩
      (fun _ h => (contDiffAt_const.mul contDiffAt_id).inv (mul_ne_zero two_ne_zero h.ne'))
  exact Cost.slow hh le_rfl

lemma exterior.gain (h : exterior b) (hf : Cost b 0 0 f) (hg : Cost b 0 0 g)
    (he : Cost b 0 A (g-f)) (hm : Cost b 0 1 (g-fixedField base))
    (hn : Cost b 0 1 (f-fixedField base))
    (hr : Cost b 0 (A-1) (residualOf g - residualOf f)) :
    Cost b 0 (A+1) (g-f) := by
  have hu := (Cost.nat b 0 2).times hr (C := A+1) (by push_cast; linarith)
  have hv := (Cost.nat b 0 3).times he.lap (C := A+1) (by push_cast; linarith)
  have hw := he.mul (hm.add hn)
  refine (h.inverse.times ((hu.add hv).sub hw) (by simp : A+1 ≤ 0+(A+1))).congr fun i => ?_
  let p := b i
  have hq := (p.c.base.valid.gap_smooth p.x p.spot.closed).continuousAt.eventually_ne
    (M.off _ (h i)).2
  filter_upwards [hf.nearby i,hg.nearby i,
    (continuousAt_fst : ContinuousAt Prod.fst p.loc).eventually (Ioi_mem_nhds p.pos),
    (continuousAt_snd.snd : ContinuousAt (fun z : Box N => z.2.2) p.loc).eventually hq]
    with z hf' hg' hz hy
  let a := p.c.run z.2.1
  let F₁ := f a p.D
  let F₂ := g a p.D
  let r := z.1
  let x := z.2.2
  have hd : 0 < 2*|a.d.q x| := mul_pos two_pos (abs_pos.mpr hy)
  have ht : 0 < r := hz
  change (F₂-F₁) r x = (2*|a.d.q x|)⁻¹ * (r^2 * (F a.d r (F₂ r) x / r^2 -
    F a.d r (F₁ r) x / r^2) + r^3 * Lap ((F₂-F₁) r) x -
      (F₂-F₁) r x * ((F₂ r x-a.d.m x)+(F₁ r x-a.d.m x)))
  rw [← sub_div,pde_diff (f := F₁) (g := F₂) (h := r) hf' hg',
    mul_div_cancel₀ _ (pow_ne_zero 2 ht.ne'),inv_mul_eq_div,eq_div_iff hd.ne']
  simp only [Pi.sub_apply,Data.m]
  ring

lemma Overlap.matching (H : Overlap b) (hv : Calibrated v) (R : Whorl.Branches M.P v)
    (hV : OuterPath.Built M V) (k : ℕ) :
    Cost b 0 (k+1) (innerPart R k - outerPart M V k) := by
  have hf := H.outer.control hV k
  have hg := H.inner.control R hv k
  suffices ∀ j : ℕ, j ≤ k+1 → Cost b 0 j (innerPart R k - outerPart M V k) by
    simpa using this (k+1) le_rfl
  intro j hj
  induction j with
  | zero => simpa using hg.1.sub hf.1
  | succ j ih =>
    push_cast
    exact H.far.gain hf.1 hg.1 (ih (by omega)) (H.base_error hv R k) (H.outer.base_error hV k)
      ((hg.2.1.sub hf.2.1).lower (by gcongr; omega))

end Corner.Lens
