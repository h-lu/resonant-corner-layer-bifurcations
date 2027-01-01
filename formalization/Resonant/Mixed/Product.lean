module
public import Resonant.Mixed.Linear
public import Resonant.Isolate.Gain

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


namespace Run
open Isolate

lemma bilin {S : (ι → V) → Prop} [Law R S] {u : ι → Y → W}
    (h : Run R τ P n f) (hu : Run R τ Q n u) (L : Z →L[ℝ] W →L[ℝ] V)
    (hp : ∀ {a c}, P a → Q c → S (fun i => L (a i) (c i))) :
    Run R τ S n (fun i x => L (f i x) (u i x)) := by
  induction n generalizing f u with
  | zero =>
    exact ⟨(h.reg.and hu.reg).mono fun _ hh =>
      (L.contDiff.contDiffAt.comp _ hh.1).clm_apply hh.2,hp h.val hu.val⟩
  | succ n ih =>
    apply (ih h.down hu.down).build
    intro v hv
    apply ((ih h.down (hu.next hv)).add (ih (h.next hv) hu.down)).congr
    filter_upwards [h.reg,hu.reg] with i hf hg
    filter_upwards [nearby hf,nearby hg] with y hf' hg'
    exact DFunLike.congr_fun
      (((L.hasFDerivAt.comp y hf'.hasFDerivAt).clm_apply hg'.hasFDerivAt).fderiv) _

lemma smul [Law R P] {a : ι → Y → ℝ} (h : Run R τ P n f) (ha : Path R τ false n a) :
    Run R τ P n (fun i x => a i x • f i x) :=
  ha.bilin h (ContinuousLinearMap.lsmul ℝ ℝ) fun hc hu => Law.smul (R := R) hu hc

lemma times {a : ι → Y → ℝ} (h : Path R τ false n f) (ha : Path R τ b n a) :
    Path R τ b n (fun i x => a i x • f i x) :=
  ha.bilin h (ContinuousLinearMap.lsmul ℝ ℝ) fun hc hu =>
    apply_left (hc.clm (Z := Z →L[ℝ] Z) (ContinuousLinearMap.lsmul ℝ ℝ)) hu

lemma app {T : ι → Y → Z →L[ℝ] W} (h : Path R τ false n T) (hf : Path R τ b n f) :
    Path R τ b n (fun i x => T i x (f i x)) :=
  h.bilin hf (ContinuousLinearMap.id ℝ _) fun ha hb => apply_right ha hb

lemma applyLeft {T : ι → Y → Z →L[ℝ] W} (h : Path R τ b n T) (hf : Path R τ false n f) :
    Path R τ b n (fun i x => T i x (f i x)) :=
  h.bilin hf (ContinuousLinearMap.id ℝ _) fun ha hb => apply_left ha hb

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {u w : ι → Y → A}

lemma mul (h : Path R τ b n u) (g : Path R τ false n w) :
    Path R τ b n (fun i x => u i x * w i x) :=
  h.bilin g (ContinuousLinearMap.mul ℝ A) fun ha hb => ha.mul hb

lemma mul_left (h : Path R τ b n u) (g : Path R τ false n w) :
    Path R τ b n (fun i x => w i x * u i x) :=
  g.bilin h (ContinuousLinearMap.mul ℝ A) fun ha hb => hb.mul_left ha

lemma pow (h : Path R τ false n u) (k : ℕ) : Path R τ false n (fun i x => (u i x)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const R τ n 1
  | succ k ih => simp only [pow_succ]; exact ih.mul h

end Run
end Corner.Mixed
