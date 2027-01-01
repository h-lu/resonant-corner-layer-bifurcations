module
public import Resonant.Reference.Extend

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}

lemma Nice.near_two (hf : Nice K f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ᶠ z in 𝓝 (h,x), ContDiffAt ℝ 2 (f z.1) z.2 := by
  filter_upwards [hf] with h hf x hx
  filter_upwards [((hf _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)] with ⟨t,y⟩ ht
  exact ht.comp (f := fun z => (t,z)) y (contDiffAt_const.prodMk contDiffAt_id)

lemma pde_diff (hf : ContDiffAt ℝ 2 (f h) x) (hg : ContDiffAt ℝ 2 (g h) x) :
    F d h (g h) x - F d h (f h) x =
      -(h^3) * Lap ((g-f) h) x + (g-f) h x * ((g h x - d.p x) + (f h x - d.p x)) := by
  have he : Lap ((g-f) h) x = Lap (g h) x - Lap (f h) x := hg.laplacian_sub hf
  rw [he,F,F,Pi.sub_apply,Pi.sub_apply]
  ring

lemma residual_change (hc : IsCompact K) (hp : Smooth K d.p)
    (hl : 0 ≤ L) (hL : L ≤ 3/2)
    (hf : Est K L 0 f) (hg : Est K L 0 g) (he : Est K L a (g-f)) :
    Est K L (a-2) (Corner.residual d g - Corner.residual d f) := by
  have hm := (fixed_est hc hp).loss hl
  have ht := ((pow_est K L 3).neg.times he.lap (c := a) (by push_cast; linarith)).plus
    (he.times ((hg.sub hm).add (hf.sub hm)) (by simp))
  apply ht.normalized.congr
  filter_upwards [hf.smooth.near_two,hg.smooth.near_two] with h hf hg x hx
  filter_upwards [hf _ hx,hg _ hx] with ⟨t,y⟩ hf hg
  simp only [joint,Function.uncurry,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    fixed,Corner.residual,← sub_div]
  exact congrArg (· / t^2) (pde_diff hf hg (d := d)).symm

lemma off_abs (hp : Smooth K p) (hn : ∀ x ∈ K, p x ≠ 0) :
    Smooth K (fun x => |p x|) := by
  intro x hx
  exact (hp _ hx).norm ℝ (hn _ hx)

lemma off_inv (hp : Smooth K p) (hn : ∀ x ∈ K, p x ≠ 0) :
    Smooth K (fun x => (2 * |p x|)⁻¹) :=
  fun _ hx => (contDiffAt_const.mul (off_abs hp hn _ hx)).inv
    (mul_ne_zero two_ne_zero (abs_ne_zero.mpr (hn _ hx)))

lemma difference_gain (hc : IsCompact K) (hq : Smooth K d.q) (hn : ∀ x ∈ K, d.q x ≠ 0)
    (hf : Nice K f) (hg : Nice K g) (he : Est K 0 a (g-f))
    (hm : Est K 0 1 (g - fixed d.m)) (hm' : Est K 0 1 (f - fixed d.m))
    (hr : Est K 0 (a-1) (Corner.residual d g - Corner.residual d f)) :
    Est K 0 (a+1) (g-f) := by
  have hu := (pow_est K 0 2).times hr (c := a+1) (by push_cast; linarith)
  have hv := (pow_est K 0 3).times he.lap (c := a+1) (by push_cast; linarith)
  have hw := he.times (hm.add hm') (c := a+1) le_rfl
  apply ((fixed_est hc (off_inv hq hn)).times ((hu.plus hv).minus hw) (c := a+1)
    (by simp)).congr
  filter_upwards [hf.near_two,hg.near_two,small] with t hf hg hh x hx
  filter_upwards [hf _ hx,hg _ hx,continuousAt_fst.eventually (lt_mem_nhds hh.1),
    (continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually
      ((hq x hx).continuousAt.eventually_ne (hn _ hx))] with ⟨s,y⟩ hf hg hs hy
  change 0 < s at hs
  change d.q y ≠ 0 at hy
  have ht : 0 < 2 * |d.q y| := mul_pos two_pos (abs_pos.mpr hy)
  change (2 * |d.q y|)⁻¹ * (s^2 * (F d s (g s) y / s^2 - F d s (f s) y / s^2) +
    s^3 * Lap ((g-f) s) y - (g-f) s y * ((g s y-d.m y)+(f s y-d.m y))) = (g-f) s y
  rw [← sub_div,pde_diff hf hg,mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'),inv_mul_eq_div,div_eq_iff ht.ne']
  simp only [Pi.sub_apply,Data.m]
  ring


lemma compare_outer (hc : IsCompact K) (hq : Smooth K d.q) (hn : ∀ x ∈ K, d.q x ≠ 0)
    (hf : Est K 0 0 f) (hg : Est K 0 0 g)
    (hm : Est K 0 1 (g - fixed d.m)) (hm' : Est K 0 1 (f - fixed d.m))
    (h1 : Est K 0 (k-1) (Corner.residual d g))
    (h2 : Est K 0 (k-1) (Corner.residual d f)) : Est K 0 (k+1) (g-f) := by
  suffices ∀ i : ℕ, i ≤ k+1 → Est K 0 i (g-f) by simpa using this (k+1) le_rfl
  intro i hi
  induction i with
  | zero => simpa using hg.sub hf
  | succ i ih =>
    push_cast
    exact difference_gain hc hq hn hf.smooth hg.smooth (ih (by omega)) hm hm'
      ((h1.sub h2).lower (by gcongr; omega))

end Corner.RefBuild
