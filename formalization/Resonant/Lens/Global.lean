module
public import Resonant.Lens.Paste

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


lemma Cost.null (he : Same b f g) : Cost b L A (f-g) := by
  refine (zero b L A).congr fun i => ?_
  filter_upwards [he i] with z hz
  exact sub_eq_zero.mpr hz

lemma centralBand.paste (h : centralBand b) (hv : Calibrated v)
    (R : Whorl.Branches M.P v) (hV : OuterPath.Built M V) (k : ℕ) :
    Cost b 0 (k+2) (pasted R V k - innerPart R k) := by
  refine Cost.split (fun i => le_total (surfDist (b i).d (b i).x) M.r) ?_ ?_
  · exact Cost.null (close_germ fun i => i.property)
  exact Overlap.past_inner ⟨fun i => h _, fun i => ⟨(b i.val).spot.closed,i.property⟩⟩ hv R hV k

lemma exterior.paste (h : exterior b) (hv : Calibrated v)
    (R : Whorl.Branches M.P v) (hV : OuterPath.Built M V) (k : ℕ) :
    Cost b 0 (k+2) (pasted R V k - outerPart M V k) := by
  refine Cost.split (fun i => le_total (4*M.r) (surfDist (b i).d (b i).x)) ?_ ?_
  · exact Cost.null (far_germ fun i => i.property)
  refine Overlap.past_outer ⟨fun i => ⟨(b i.val).spot.closed,i.property.trans ?_⟩,
    fun _ => h _⟩ hv R hV k
  have hc : 8*M.r < (b i.val).d.r₀ := (M.fits _ (b i.val).spot.member).small
  exact (show 4*M.r ≤ 8*M.r by linarith [M.pos]).trans hc.le

lemma BoundedSeries.loss {Y : ℕ → Piece N} (h : BoundedSeries b L Y)
    (hl : L ≤ L') : BoundedSeries b L' Y :=
  fun k => ⟨(h k).1.loss hl,(h k).2.1.loss hl,(h k).2.2.loss hl⟩

lemma BoundedSeries.transfer {Y Z : ℕ → Piece N} (h : BoundedSeries b expo Y)
    (he : ∀ k : ℕ, Cost b 0 (k+2) (Z k - Y k)) : BoundedSeries b expo Z := by
  intro k
  have hf := (h k).1
  have hd (j) := (he j).loss expo_pos.le
  have hg : Cost b expo 0 (Z k) := by
    rw [← sub_add_cancel (Z k) (Y k)]
    exact ((hd k).lower (by positivity)).add hf
  refine ⟨hg,?_,?_⟩
  · rw [← sub_add_cancel (residualOf (Z k)) (residualOf (Y k))]
    exact ((hf.perturb hg expo_pos.le le_rfl (hd k)).lower (by linarith)).add (h k).2.1
  have hh := (((hd (k+1)).lower (B := k+2) (by push_cast; linarith)).sub (hd k)).add (h k).2.2
  convert hh using 1
  abel

lemma cover (p : Probe M) : p.x ∈ band p.d ∨ OuterPath.Far M p.spot := by
  rcases le_total (surfDist p.d p.x) M.r with h|h
  · have hc : 8*M.r < p.d.r₀ := (M.fits _ p.spot.member).small
    exact Or.inl ⟨p.spot.closed,h.trans (by linarith [M.pos])⟩
  exact Or.inr ⟨p.spot.closed,h⟩

lemma global_control (b : ι → Probe M) (hv : Calibrated v)
    (R : Whorl.Branches M.P v) (hV : OuterPath.Built M V) :
    BoundedSeries b expo (pasted R V) := by
  let b₁ := b ∘ (Subtype.val (p := fun i => (b i).x ∈ band (b i).d))
  let b₂ := b ∘ (Subtype.val (p := fun i => OuterPath.Far M (b i).spot))
  have h₁ : centralBand b₁ := fun i => i.property
  have h₂ : exterior b₂ := fun i => i.property
  have hu := (((Focus.direct h₁).control R hv).loss
    (show 1 ≤ expo by norm_num [expo])).transfer (h₁.paste hv R hV)
  have hw := ((Range.direct h₂).control hV).transfer (h₂.paste hv R hV)
  have hh := fun i => cover (b i)
  exact fun k => ⟨Cost.split hh (hu k).1 (hw k).1,Cost.split hh (hu k).2.1 (hw k).2.1,
    Cost.split hh (hu k).2.2 (hw k).2.2⟩

end Corner.Lens
