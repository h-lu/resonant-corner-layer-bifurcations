module
public import Resonant.Mixed.Run

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


lemma nearby {u : Y → Z} {x : Y} (h : ContDiffAt ℝ ∞ u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
  ((h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by decide)).mono
    fun _ ht => ht.differentiableAt (by simp)

namespace Run
variable [Law R P]

lemma fixed {u : ι → Z} (hu : P u) : Run R τ P n (fun i _ => u i) := by
  induction n generalizing u with
  | zero => exact ⟨Eventually.of_forall fun _ => contDiffAt_const,hu⟩
  | succ n ih =>
    apply (ih hu).build
    intro v _
    exact (ih (Law.zero (R := R) (P := P))).congr (Eventually.of_forall fun i =>
      Eventually.of_forall fun x => by simp [step])

lemma add (h : Run R τ P n f) (g' : Run R τ P n g) :
    Run R τ P n (fun i x => f i x + g i x) := by
  induction n generalizing f g with
  | zero =>
    exact ⟨(h.reg.and g'.reg).mono fun _ hh => hh.1.add hh.2,
      Law.add (R := R) h.val g'.val⟩
  | succ n ih =>
    apply (ih h.down g'.down).build
    intro v hv
    apply (ih (h.next hv) (g'.next hv)).congr
    filter_upwards [h.reg,g'.reg] with i hf hg
    filter_upwards [nearby hf,nearby hg] with y hf' hg'
    simp only [step,fderiv_fun_add hf' hg',add_apply]

lemma sub (h : Run R τ P n f) (g' : Run R τ P n g) :
    Run R τ P n (fun i x => f i x - g i x) := by
  induction n generalizing f g with
  | zero =>
    exact ⟨(h.reg.and g'.reg).mono fun _ hh => hh.1.sub hh.2,
      Law.sub (R := R) h.val g'.val⟩
  | succ n ih =>
    apply (ih h.down g'.down).build
    intro v hv
    apply (ih (h.next hv) (g'.next hv)).congr
    filter_upwards [h.reg,g'.reg] with i hf hg
    filter_upwards [nearby hf,nearby hg] with y hf' hg'
    simp only [step,fderiv_fun_sub hf' hg',sub_apply]

lemma neg (h : Run R τ P n f) : Run R τ P n (fun i x => -f i x) := by
  simpa only [zero_sub] using (fixed (Law.zero (R := R) (P := P))).sub h

end Run

lemma Run.post [Law R Q] (h : Run R τ P n f) (L : ι → Z →L[ℝ] W)
    (hp : ∀ {u}, P u → Q (fun i => L i (u i))) :
    Run R τ Q n (fun i x => L i (f i x)) := by
  induction n generalizing f with
  | zero =>
    exact ⟨h.reg.mono fun i hi => (L i).contDiff.contDiffAt.comp _ hi,hp h.val⟩
  | succ n ih =>
    apply (ih h.down).build
    intro v hv
    apply (ih (h.next hv)).congr
    filter_upwards [h.reg] with i hf
    filter_upwards [nearby hf] with y hf'
    exact DFunLike.congr_fun (((L i).hasFDerivAt.comp y hf'.hasFDerivAt).fderiv) _

lemma Run.clm (h : Path R τ b n f) (L : Z →L[ℝ] W) :
    Path R τ b n (fun i x => L (f i x)) :=
  h.post (fun _ => L) fun hw => hw.clm L

lemma Run.const (R : Regime ι) (τ : ι → Y) (n : ℕ) (z : Z) :
    Path R τ false n (fun _ _ => z) := Run.fixed (Cost.const R z)

lemma Run.prod {g : ι → Y → W} (h : Path R τ b n f) (g' : Path R τ b n g) :
    Path R τ b n (fun i x => (f i x,g i x)) := by
  induction n generalizing f g with
  | zero =>
    exact ⟨(h.reg.and g'.reg).mono fun _ hh => hh.1.prodMk hh.2,h.val.prod g'.val⟩
  | succ n ih =>
    apply (ih h.down g'.down).build
    intro v hv
    apply (ih (h.next hv) (g'.next hv)).congr
    filter_upwards [h.reg,g'.reg] with i hf hg
    filter_upwards [nearby hf,nearby hg] with y hf' hg'
    exact DFunLike.congr_fun ((hf'.hasFDerivAt.prodMk hg'.hasFDerivAt).fderiv) _
end Corner.Mixed
