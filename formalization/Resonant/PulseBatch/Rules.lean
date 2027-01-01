module
public import Resonant.PulseBatch.Actions

@[expose] public noncomputable section
namespace Corner.PulseBatch
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : Letter N} {e : ι}

lemma nearby (hf : ContDiffAt ℝ ∞ (view f e) ((t,h),x)) :
    ∀ᶠ z in 𝓝 ((t,h),x), DifferentiableAt ℝ (view f e) z :=
  ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
    fun _ hz => hz.differentiableAt (by simp)

lemma dt (hf : DifferentiableAt ℝ (view f e) ((t,h),x)) :
    DifferentiableAt ℝ (fun s => f e s h x) t :=
  hf.comp (f := fun s => ((s,h),x)) t
    ((differentiableAt_id.prodMk (differentiableAt_const h)).prodMk (differentiableAt_const x))

lemma sliced (hf : DifferentiableAt ℝ (view f e) ((t,h),x)) :
    DifferentiableAt ℝ (joint (f e t)) (h,x) :=
  hf.comp (f := fun z : ℝ × E N => ((t,z.1),z.2)) (h,x)
    (((differentiableAt_const _).prodMk differentiableAt_fst).prodMk differentiableAt_snd)

lemma At.act_add (hf : At K h f) (hg : At K h g) (α : Letter N) :
    Same K h (PulseBatch.act α (f+g)) (PulseBatch.act α f + PulseBatch.act α g) := by
  intro e t x hx
  filter_upwards [nearby (hf e t x hx),nearby (hg e t x hx)] with ⟨⟨s,r⟩,y⟩ hf hg
  rcases α with _|(_|i)
  · exact ((dt hf).hasDerivAt.add (dt hg).hasDerivAt).deriv
  · exact (congrArg (r * ·) ((d_h (sliced hf)).hasDerivAt.add
      (d_h (sliced hg)).hasDerivAt).deriv).trans (mul_add ..)
  exact DFunLike.congr_fun ((d_x (sliced hf)).hasFDerivAt.add (d_x (sliced hg)).hasFDerivAt).fderiv _

lemma At.act_mul (hf : At K h f) (hg : At K h g) (α : Letter N) :
    Same K h (PulseBatch.act α (f*g)) (PulseBatch.act α f * g + f * PulseBatch.act α g) := by
  intro e t x hx
  filter_upwards [nearby (hf e t x hx),nearby (hg e t x hx)] with ⟨⟨s,r⟩,y⟩ hf hg
  rcases α with _|(_|i)
  · exact ((dt hf).hasDerivAt.mul (dt hg).hasDerivAt).deriv
  · refine (congrArg (r * ·) ((d_h (sliced hf)).hasDerivAt.mul
      (d_h (sliced hg)).hasDerivAt).deriv).trans ?_
    simp [view,PulseBatch.act,actD]
    ring
  refine (DFunLike.congr_fun ((d_x (sliced hf)).hasFDerivAt.mul
    (d_x (sliced hg)).hasFDerivAt).fderiv (RefBuild.axis i)).trans ?_
  simp [view,PulseBatch.act,actD,NormalODE.df]
  ring

lemma LocalEq.symm (he : LocalEq K f g) : LocalEq K g f := he.mono fun _ hh => hh.symm

lemma LocalEq.act (he : LocalEq K f g) (α : Letter N) :
    LocalEq K (PulseBatch.act α f) (PulseBatch.act α g) := he.mono fun _ hh => hh.act _

lemma Ready.congr (hf : Ready K f) (he : LocalEq K f g) : Ready K g := by
  filter_upwards [hf,he] with h hf he using hf.congr he

lemma Ready.act (hf : Ready K f) (α : Letter N) : Ready K (PulseBatch.act α f) :=
  hf.mono fun _ hh => hh.act _

lemma Ready.add (hf : Ready K f) (hg : Ready K g) : Ready K (f+g) := by
  filter_upwards [hf,hg] with h hf hg using hf.add hg

lemma Ready.mul (hf : Ready K f) (hg : Ready K g) : Ready K (f*g) := by
  filter_upwards [hf,hg] with h hf hg using hf.mul hg

lemma Ready.act_add (hf : Ready K f) (hg : Ready K g) (α : Letter N) :
    LocalEq K (PulseBatch.act α (f+g)) (PulseBatch.act α f + PulseBatch.act α g) := by
  filter_upwards [hf,hg] with h hf hg using hf.act_add hg α

lemma Ready.act_mul (hf : Ready K f) (hg : Ready K g) (α : Letter N) :
    LocalEq K (PulseBatch.act α (f*g)) (PulseBatch.act α f * g + f * PulseBatch.act α g) := by
  filter_upwards [hf,hg] with h hf hg using hf.act_mul hg α

lemma lift_ready (hu : Nice K u) : Ready K (lift u : Batch ι N) := by
  filter_upwards [hu] with h hu e t x hx
  exact (hu x hx).comp (f := fun z : Point N => (z.1.2,z.2)) ((t,h),x)
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)

lemma lift_time (u : Family N) : act none (lift u : Batch ι N) = 0 := by
  ext
  simp [act,lift]

lemma lift_space (u : Family N) (o : Option (Fin N)) :
    act (some o) (lift u : Batch ι N) = lift (actD o u) := rfl


end Corner.PulseBatch
