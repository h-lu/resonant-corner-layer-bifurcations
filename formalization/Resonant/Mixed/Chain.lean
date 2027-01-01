module
public import Resonant.Mixed.Product
public import Resonant.Germ.Powers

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


open Corner.Germ Isolate
variable {G : Z → W} {z : Z}

lemma chain_step {i : ι} {y : Y} (hf : ContDiffAt ℝ ∞ (f i) y)
    (hg : ContDiffAt ℝ ω G (f i y)) (v : ι → Y) :
    step (fun j x => G (f j x)) v i =ᶠ[𝓝 y]
      (fun x => fderiv ℝ G (f i x) (step f v i x)) := by
  filter_upwards [nearby hf,hf.continuousAt.eventually (hg.eventually (by simp))]
    with x hd ht
  exact DFunLike.congr_fun
    (((ht.differentiableAt (by simp)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv) _

lemma Run.map (h : Path R τ false n f) (hg : ContDiffAt ℝ ω G z)
    (ht : Tendsto (fun i => f i (τ i)) R.l (𝓝 z)) :
    Path R τ false n (fun i x => G (f i x)) := by
  induction n generalizing W with
  | zero =>
    have hc : Cost R false (fun i => G (f i (τ i))) :=
      Cost.of_le (Rate.const R (show 0 ≤ ‖G z‖ + 1 by positivity))
        ((hg.continuousAt.tendsto.comp ht).norm.eventually (Iic_mem_nhds (lt_add_one _)))
    refine ⟨?_,hc⟩
    filter_upwards [h.reg,ht.eventually (hg.eventually (by simp))] with i hi ha
    exact (ha.of_le le_top).comp _ hi
  | succ n ih =>
    apply (ih h.down hg).build
    intro v hv
    have hd := ih h.down (hg.fderiv_right (m := ω) (by simp))
    apply (hd.app (h.next hv)).congr
    filter_upwards [h.reg,ht.eventually (hg.eventually (by simp))] with i hi ha
    exact chain_step hi ha v

lemma step_sub (h : Path R τ false n f) (h' : Path R τ false n g) (v : ι → Y) :
    ∀ᶠ i in R.l, step (fun j x => f j x - g j x) v i =ᶠ[𝓝 (τ i)]
      (fun x => step f v i x - step g v i x) := by
  filter_upwards [h.reg,h'.reg] with i hf hg
  filter_upwards [nearby hf,nearby hg] with y hf' hg'
  simp only [step,fderiv_fun_sub hf' hg',sub_apply]

lemma Run.delta (h : Path R τ false n f) (h' : Path R τ false n g)
    (he : Path R τ true n (fun i x => f i x - g i x)) (hg : ContDiffAt ℝ ω G 0)
    (ht : Tendsto (fun i => f i (τ i)) R.l (𝓝 0))
    (ht' : Tendsto (fun i => g i (τ i)) R.l (𝓝 0)) :
    Path R τ true n (fun i x => G (f i x) - G (g i x)) := by
  induction n generalizing W with
  | zero =>
    exact ⟨((h.map hg ht).sub (h'.map hg ht')).reg,flat_comp hg ht ht' he.val⟩
  | succ n ih =>
    apply (ih h.down h'.down he.down hg).build
    intro v hv
    have hd := hg.fderiv_right (m := ω) (by simp)
    have hδ := ih h.down h'.down he.down hd
    have hx := (he.next hv).congr ((step_sub h h' v).mono fun _ hi => hi.symm)
    apply ((hδ.applyLeft (h.next hv)).add ((h'.down.map hd ht').app hx)).congr
    filter_upwards [step_sub (h.map hg ht) (h'.map hg ht') v,h.reg,h'.reg,
      ht.eventually (hg.eventually (by simp)),ht'.eventually (hg.eventually (by simp))]
      with i hsub hf hf' h₁ h₂
    filter_upwards [hsub,chain_step hf h₁ v,chain_step hf' h₂ v] with y h0 h1 h2
    rw [h0,h1,h2,sub_apply,map_sub]
    abel
end Corner.Mixed
