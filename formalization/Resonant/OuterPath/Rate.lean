module
public import Resonant.OuterPath.Regular

@[expose] public noncomputable section
namespace Corner.OuterPath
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
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


def base : Slow N ℝ := fun a => a.d.m
def mass : Slow N ℝ := fun a => rate a.d
def distance (M : Setup N) : Slow N ℝ := fun a => phase a.d M.η
def err (M : Setup N) : Slow N ℝ := fun a => defect a.d M.η
def edge (M : Setup N) : Slow N ℝ := fun a => amplitude a.d M.η M.χb

lemma nonzero {a : ι → X} {f : ι → X → ℝ} {g : ℝ → Y}
    (hf : Tame a f) (hh : ∃ c > 0, ∀ i, c ≤ |f i (a i)|)
    (hg : ∀ t : ℝ, t ≠ 0 → ContDiffAt ℝ ∞ g t) : Tame a (fun i => g ∘ f i) := by
  obtain ⟨c,hc,hh⟩ := hh
  obtain ⟨C,_,hC⟩ := hf.value
  have hk := (isCompact_closedBall (0:ℝ) C).inter_right
    (isClosed_le (f := fun _ => c) continuous_const continuous_abs)
  refine hf.map hk (fun t ht => hg _ (abs_pos.mp (hc.trans_le ht.2))) fun i => ⟨?_,hh i⟩
  rw [mem_closedBall,dist_zero_right]
  exact hC i

lemma positive {a : ι → X} {f : ι → X → ℝ} {g : ℝ → Y}
    (hf : Tame a f) (hh : ∃ c > 0, ∀ i, c ≤ f i (a i))
    (hg : ∀ t : ℝ, 0 < t → ContDiffAt ℝ ∞ g t) : Tame a (fun i => g ∘ f i) := by
  obtain ⟨c,hc,hh⟩ := hh
  obtain ⟨C,_,hC⟩ := hf.value
  refine hf.map (isCompact_Icc (a := c) (b := C))
    (fun _ ht => hg _ (hc.trans_le ht.1)) fun i => ⟨hh i,?_⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hC i))

lemma abs_seen (hb : ∀ i, Far M (b i)) : Seen b (fun a x => |a.d.q x|) := by
  obtain ⟨c,hc,h⟩ := M.lower_gap
  exact nonzero (g := abs) (gap_seen b).tame
    ⟨c,hc,fun i => h _ (b i).member _ (hb i)⟩ (fun _ ht => contDiffAt_id.norm ℝ ht)

lemma base_stable (M : Setup N) : Stable M base := by
  refine ⟨fun c _ z hz => ?_,fun {ι b} hb => ?_⟩
  · exact (mean_reg hz.1).add (((c.base.valid.gap_smooth _ hz.1).norm ℝ hz.2).comp
      (f := Prod.snd) z contDiffAt_snd)
  exact (mean_seen b).tame.plus (abs_seen hb).tame

lemma mass_stable (M : Setup N) : Stable M mass := by
  refine ⟨fun c _ z hz => ((rate_pos c.base.valid).1 _ hz).comp (f := Prod.snd) z
    contDiffAt_snd,fun {ι b} hb => ?_⟩
  obtain ⟨c,hc,h⟩ := M.lower_gap
  exact positive (g := fun t => Real.sqrt (2*t)) (abs_seen hb).tame
    ⟨c,hc,fun i => h _ (b i).member _ (hb i)⟩
    (fun _ ht => (contDiffAt_const.mul contDiffAt_id).sqrt (mul_pos two_pos ht).ne')

lemma mass_inv (M : Setup N) : Stable M (fun a x => (mass a x)⁻¹) := by
  refine ⟨fun c hc z hz => ((mass_stable M).joint c hc z hz).inv
    ((rate_pos c.base.valid).2 _ hz).ne',fun {ι b} hb => ?_⟩
  obtain ⟨c,hc,h⟩ := M.lower_rate
  exact positive (g := Inv.inv) ((mass_stable M).bound hb).tame
    ⟨c,hc,fun i => h _ (b i).member _ (hb i)⟩ (fun _ ht => contDiffAt_id.inv ht.ne')

lemma mass_sq_inv (M : Setup N) : Stable M (fun a x => (mass a x ^ 2)⁻¹) := by
  simp_rw [← inv_pow]
  exact (mass_inv M).post (f := fun t => t^2) (contDiff_id.pow _)


end Corner.OuterPath
