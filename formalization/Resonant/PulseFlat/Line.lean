module
public import Resonant.PulseFlat.Taylor

@[expose] public noncomputable section
namespace Corner.PulseFlat
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}

def affine (P Q : ι → Field N) : Batch ι N := fun e t _ => P e + t • Q e

lemma flat_zero (d : Data N) : Flat d (0 : ι → Field N) := by
  refine ⟨fun _ _ _ => contDiffAt_const,fun _ _ _ k => ?_,fun k => ⟨1,one_pos,?_⟩⟩
  · simp
  intro e x _
  simp

lemma Flat.affine_at (hp : Flat d P) (hq : Flat d Q) (h : ℝ) : At d.closed h (affine P Q) := by
  intro e t x hx
  exact ((hp.reg e x hx).comp (f := Prod.snd) ((t,h),x) contDiffAt_snd).add
    (contDiffAt_fst.fst.smul ((hq.reg e x hx).comp (f := Prod.snd) ((t,h),x) contDiffAt_snd))

lemma affine_time (P Q : ι → Field N) : act none (affine P Q) = affine Q 0 := by
  ext e t h x
  simp only [act,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,add_zero]
  simp

lemma affine_log (P Q : ι → Field N) : act (some none) (affine P Q) = 0 := by
  ext
  simp [act,actD,affine]

lemma Flat.affine_dir (hp : Flat d P) (hq : Flat d Q) (hk : K ⊆ d.closed) (i : Fin N) :
    LocalEq K (act (some (some i)) (affine P Q))
      (affine (fun e => Away.dir (P e) i) (fun e => Away.dir (Q e) i)) := by
  refine Eventually.of_forall fun h e t x hx => ?_
  have he (R : ι → Field N) (hr : Flat d R) :
      ∀ᶠ z : Point N in 𝓝 ((t,h),x), DifferentiableAt ℝ (R e) z.2 :=
    continuousAt_snd.eventually (((hr.reg e x (hk hx)).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp) |>.mono fun _ hh =>
        hh.differentiableAt (by simp))
  filter_upwards [he P hp,he Q hq] with ⟨⟨s,r⟩,y⟩ h₁ h₂
  change fderiv ℝ (P e + s • Q e) y (RefBuild.axis i) = _
  rw [fderiv_add h₁ (h₂.const_smul s),fderiv_const_smul h₂]
  rfl

lemma Flat.fast (hp : Flat d P) (hq : Flat d Q) (hd : Geometry d) (hz : Zone T K) :
    Fast K T.ρ 0 (affine P Q) := by
  intro n
  induction n generalizing P Q with
  | zero =>
    refine ⟨Eventually.of_forall fun h e t x hx =>
      hp.affine_at hq h e t x (hz.band hx).1,fun m => ?_⟩
    obtain ⟨C,hC,hh⟩ := hp.rates hd T m
    refine ⟨C,hC,Eventually.of_forall fun h e x hx => ?_⟩
    simpa [affine] using hh e x (hz.inside hx)
  | succ n ih =>
    refine ⟨ih hp hq,fun α => ?_⟩
    rcases α with _|(_|i)
    · rw [affine_time]
      exact ih hq (flat_zero d)
    · rw [affine_log]
      exact zero_fast _ _ _ _
    exact (ih (hp.dir i) (hq.dir i)).congr
      (hp.affine_dir hq (fun _ hx => (hz.band hx).1) i).symm


end Corner.PulseFlat
