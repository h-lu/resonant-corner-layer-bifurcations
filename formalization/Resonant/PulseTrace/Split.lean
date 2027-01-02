module
public import Resonant.PulseTrace.Transfer

@[expose] public noncomputable section
namespace Corner.PulseTrace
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
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}
open PulseTrace

def inner (ν : Normal) (d : Data N) (D : Set (E N)) (η : Line) (U : Family N) (r : ℝ) :
    Family N := fun h y => traceError d (U h) r y - innerTerm ν d D η h y r

def observed (ν : Normal) (d : Data N) (D : Set (E N)) (η : Line) (U : Family N)
    (P Q : ι → Field N) (X : Field N → Family N) : Batch (ι × Radius d) N :=
  fun e t => inner ν (datum d P Q e.1 t) D η (path P Q (trial U X) e.1 t) e.2.val

lemma observed_eq (ν : Normal) (D : Set (E N)) (η : Line) (U : Family N)
    (X : Field N → Family N) (e : ι × Radius d) (t : ℝ) (P Q : ι → Field N) :
    observed ν d D η U P Q X e t =
      inner ν d D η U e.2.val + advect d (path P Q X) e t := by
  ext h y
  let R := P e.1 + t • Q e.1
  let r := e.2.val
  let x := d.atR y r
  change U h x + (R x + X R h x) - (d.p x + R x) -
    (if r = 0 then 0 else |d.q x|) - innerTerm ν d D η h y r =
    U h x - d.p x - (if r = 0 then 0 else |d.q x|) - innerTerm ν d D η h y r + X R h x
  ring

lemma path_reg (hu : ContDiffAt ℝ (i:ℕ∞ω) (joint U) (h,x)) :
    ContDiffAt ℝ i (fun t => U (h*Real.exp t) x) 0 := by
  have he : ContDiffAt ℝ (i:ℕ∞ω) (joint U) (h*Real.exp 0,x) := by simpa
  exact he.comp (f := fun t => (h*Real.exp t,x)) 0 (by fun_prop)

lemma logs_germ (hu : ContDiffAt ℝ ∞ (joint U) (h,x)) (hv : ContDiffAt ℝ ∞ (joint V) (h,x))
    (i : ℕ) : logs i (U+V) h =ᶠ[𝓝 x] logs i U h + logs i V h := by
  have hc : ContinuousAt (fun y : E N => (h,y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually ((hu.of_le (by simp : (i:ℕ∞ω) ≤ ∞)).eventually (by simp)),
    hc.eventually ((hv.of_le (by simp : (i:ℕ∞ω) ≤ ∞)).eventually (by simp))] with y hu hv
  exact iteratedDeriv_add (path_reg hu) (path_reg hv)

lemma read_inner (hu : ContDiffAt ℝ ∞ (freeze (actualTrace ν d D U η) r) (h,y,r)) (i : ℕ) :
    ContDiffAt ℝ ∞ (logs i (inner ν d D η U r) h) y ∧
    ContDiffAt ℝ ∞ (joint (inner ν d D η U r)) (h,y) := by
  refine ⟨section_smooth (logAt_smooth hu i),?_⟩
  exact hu.comp (f := fun z : ℝ × E N => (z.1,z.2,r)) (h,y)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))


end Corner.PulseTrace
