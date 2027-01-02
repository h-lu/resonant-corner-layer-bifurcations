module
public import Resonant.PulseCoeff.Expansion
public import Resonant.FirstTrace.Frame

@[expose] public noncomputable section
namespace Corner.PulseCoeff
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus FiniteMean
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

variable {m : ℕ} {j₀ : ControlLine}

lemma cube (K : Set (E N)) : Expansion K 3 (cubeH N) := by
  unfold cubeH
  simpa using Expansion.const (pow_est K 0 3)

variable (B : Coefficients d U K)
lemma order (hg : Expansion d.closed 0 G) (hf : Expansion d.closed 3 F) :
    Expansion d.closed 3 (B.step G F) := by
  have ht := (cube d.closed).times (hg.add (hf.lower (by norm_num))).lap
    (c := 3) (by norm_num)
  have hu := (Expansion.const B.gain).times hf (c := 3) (by norm_num)
  exact (Expansion.const B.bounded).times ((ht.sub hu).sub (hf.times hf (by norm_num))) (by norm_num)

lemma control (hg : Expansion d.closed 0 G) (n : ℕ) : Expansion d.closed 3 (B.iter G n) := by
  induction n with
  | zero => exact .zero _ _
  | succ n ih => exact order B hg ih


lemma prefix_bound (hd : Geometry d) (q : Terms p) (i : ℕ) :
    Expansion d.closed 0 (held (prefixMap p i)) := by
  have he : held (prefixMap p i) = ∑ j ∈ Finset.range i,
      (atom (fun u => (u j).1) (fixed (left p j)) +
       atom (fun u => (u j).2) (fixed (right p j))) := by
    funext u h x
    simp only [held,fixed,prefixMap,prior,Finset.sum_apply,Annulus.split,atom,Pi.add_apply,
      Pi.smul_apply]
  rw [he]
  apply Expansion.sum
  intro j _
  exact .add (.term (coord j).1 (fixed_est hd.compact
    fun _ _ => (q.one j).reg.contDiffAt)) (.term (coord j).2 (fixed_est hd.compact
    fun _ _ => (q.two j).reg.contDiffAt))



def active (F : Controls → Family N) (j : ControlLine) (z : ℝ × ℝ × E N) :=
  F (alongControl j z.1) z.2.1 z.2.2

def higher (F : Controls → Family N) (m : ℕ) (j : ControlLine) (h : ℝ) (x : E N) :=
  iteratedDeriv m (fun a => F (alongControl j a) h x) 0

lemma Expansion.joint (hf : Expansion K a F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ j b, ContDiffAt ℝ ∞ (active F j) (b,h,x) := by
  induction hf with
  | @term R U hr hu =>
    filter_upwards [hu.smooth] with h hi x hx j b
    exact ((hr.smooth j).contDiffAt.comp (b,h,x) contDiffAt_fst).mul
      ((hi x hx).comp (b,h,x) contDiffAt_snd)
  | add _ _ i j =>
    filter_upwards [i,j] with h h₁ h₂ x hx u b
    exact (h₁ x hx u b).add (h₂ x hx u b)
  | congr _ he i =>
    filter_upwards [i,he] with h h₁ h₂ x hx u b
    apply (h₁ x hx u b).congr_of_eventuallyEq
    filter_upwards [(continuousAt_snd (p := (b,h,x))).eventually (h₂ _ hx)] with z hz
    exact (hz (alongControl u z.1)).symm

lemma Expansion.spatial (hf : Expansion K a F) (m : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ j, ContDiffAt ℝ ∞ (higher F m j h) x := by
  filter_upwards [hf.joint] with h hi x hx j
  have H := (hi x hx j 0).comp (f := fun z : ℝ × E N => (z.1,h,z.2)) (0,x)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact FirstTrace.section_inf H m


end Corner.PulseCoeff
