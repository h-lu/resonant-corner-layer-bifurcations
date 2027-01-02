module
public import Resonant.FiniteMean.Read
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

def lift (U : Family N) : Controls → Family N := fun _ => U
def cubeH (N : ℕ) : Controls → Family N := fun _ h _ => h^3

lemma cube_bound (K : Set (E N)) : Bound K 3 (cubeH N) := by
  unfold cubeH
  simpa using Bound.const (pow_est K 0 3)

/-- Local inverse and leading coefficient of the outer equation, cut off
away from the interface. The remainder is twice the error in the bulk. -/
structure Coefficients (d : Data N) (U : Family N) (K : Set (E N)) where
  inv : Family N
  lead : Family N
  err : Family N
  bounded : Est d.closed 0 0 inv
  basic : Est d.closed 0 0 lead
  gain : Est d.closed 0 1 err
  inverse : ∀ h, ∀ x ∈ K, lead h x * inv h x = 1
  exact : ∀ h, ∀ x ∈ K, lead h x + err h x = 2*(U h x - d.p x)

namespace Coefficients
variable (B : Coefficients d U K)

def step (G F : Controls → Family N) :=
  lift B.inv * (cubeH N * lap (G+F) - lift B.err * F - F*F)

def iter (G : Controls → Family N) : ℕ → Controls → Family N
  | 0 => 0
  | n+1 => B.step G (iter G n)

lemma order (hg : Bound d.closed 0 G) (hf : Bound d.closed 3 F) :
    Bound d.closed 3 (B.step G F) := by
  have ht := (cube_bound d.closed).times (hg.add (hf.lower (by norm_num))).lap
    (c := 3) (by norm_num)
  have hu := (Bound.const B.gain).times hf (c := 3) (by norm_num)
  exact (Bound.const B.bounded).times ((ht.sub hu).sub (hf.times hf (by norm_num))) (by norm_num)

lemma control (hg : Bound d.closed 0 G) (n : ℕ) : Bound d.closed 3 (B.iter G n) := by
  induction n with
  | zero => exact .zero _ _
  | succ n ih => exact B.order hg ih

lemma lap_sub (hf : Bound d.closed a F) (hg : Bound d.closed a G)
    (hi : Bound d.closed b (F-G)) : Bound d.closed b (lap F - lap G) := by
  apply hi.lap.congr
  filter_upwards [hf.finite_order 2,hg.finite_order 2] with t ht ht' x hx
  filter_upwards [ht _ hx,ht' _ hx] with ⟨s,y⟩ h₁ h₂ u
  have hF : ContDiffAt ℝ 2 (F u s) y := (h₁ u).comp (f := fun z => (s,z)) y
    (contDiffAt_const.prodMk contDiffAt_id)
  have hG : ContDiffAt ℝ 2 (G u s) y := (h₂ u).comp (f := fun z => (s,z)) y
    (contDiffAt_const.prodMk contDiffAt_id)
  exact hF.laplacian_sub hG

lemma gain_one {F' : Controls → Family N}
    (hg : Bound d.closed 0 G) (hf : Bound d.closed 3 F) (hf' : Bound d.closed 3 F')
    (hi : Bound d.closed a (F-F')) :
    Bound d.closed (a+1) (B.step G F - B.step G F') := by
  have h₁ := hg.add (hf.lower (by norm_num))
  have h₂ := hg.add (hf'.lower (by norm_num))
  have h₃ := lap_sub h₁ h₂ (b := a) (by rw [add_sub_add_left_eq_sub]; exact hi)
  have ht := (cube_bound d.closed).times h₃ (c := a+1) (by linarith)
  have hu := ((Bound.const B.gain).add ((hf.add hf').lower (by norm_num))).times hi
    (c := a+1) (by linarith)
  have H := (Bound.const B.bounded).times (ht.sub hu) (c := a+1) (by simp)
  convert H using 1
  unfold step lift
  ring

lemma increments (hg : Bound d.closed 0 G) (n : ℕ) :
    Bound d.closed ((n:ℝ)+3) (B.iter G (n+1) - B.iter G n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,show B.iter G 0 = 0 from rfl,sub_zero]
    exact B.control hg 1
  | succ n ih =>
    rw [show ((n+1 : ℕ):ℝ)+3 = ((n:ℝ)+3)+1 by push_cast; ring]
    exact B.gain_one hg (B.control hg _) (B.control hg _) ih

end Coefficients


end Corner.FiniteMean
