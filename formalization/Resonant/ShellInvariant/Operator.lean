module
public import Resonant.ShellInvariant.Derivative

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}

lemma Fixed.at_time (hY : Fixed g O Y) (s : ℝ) :
    Fixed g O (fun y => Y y s) := fun y hy => congrFun (hY y hy) s

lemma Fixed.rd (hY : Fixed g O Y) (i : ℕ) : Fixed g O (NormalODE.rd Y i) :=
  fun y hy => congrArg (iteratedDeriv i) (hY y hy)

lemma Fixed.slow (hY : Fixed g O Y) (ho : IsOpen O) (hg : MapsTo g O O)
    (hr : Reg O Y) : Fixed g O (RefBuild.slow Y) := by
  intro x hx
  ext s
  rw [slow_eq hr (hg hx),slow_eq hr hx]
  exact ((hY.at_time s).lap ho) x hx

lemma Fixed.mixed (hY : Fixed g O Y) (ho : IsOpen O) (hg : MapsTo g O O)
    (hs : Smooth O ρ) (hr : Fixed g O ρ) : Fixed g O (RefBuild.mixed ρ Y) := by
  intro x hx
  ext s
  rw [mixed_eq (hs _ (hg hx)),mixed_eq (hs _ hx),hr.lap ho x hx,hr.grad ho hx,
    ((hY.rd 1).at_time s).grad ho hx,g.inner_map_map,hY.rd 1 x hx]

lemma Fixed.flux (hp : Fixed g O p) (ho : IsOpen O) (hc : Fixed g O γ)
    (hr : Fixed g O ρ) : Fixed g O (RefBuild.flux γ ρ p) := by
  intro x hx
  rw [RefBuild.flux,RefBuild.flux,hr.grad ho hx,hp.differential ho hx,hc x hx]

lemma level (ho : IsOpen O) (hg : MapsTo g O O) (hf : Fixed g O f)
    (hs : ∀ i ≤ j, Reg O (W i)) (hw : ∀ i ≤ j, Fixed g O (W i)) :
    Fixed g O (if j = 0 then coeff f else slow (W (j-1))) := by
  split
  · exact fun x hx => congrArg (fun a (_ : ℝ) => a) (hf x hx)
  · exact (hw _ (Nat.sub_le ..)).slow ho hg (hs _ (Nat.sub_le ..))

lemma inner_rhs (ho : IsOpen O) (hg : MapsTo g O O) (hf : Fixed g O f)
    (hr : Smooth O ρ) (hρ : Fixed g O ρ)
    (hs : ∀ i ≤ j, Reg O (W i)) (hw : ∀ i ≤ j, Fixed g O (W i)) :
    Fixed g O (source ρ f W j) := by
  intro x hx
  simp only [source,Pi.sub_apply,Pi.add_apply,(hw j le_rfl).mixed ho hg hr hρ x hx,
    level ho hg hf hs hw x hx,cross,Finset.sum_apply,Pi.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hw _ (Finset.mem_range.mp hi) x hx,hw _ (Nat.sub_le ..) x hx]

lemma outer_rhs (ho : IsOpen O) (hg : MapsTo g O O) (hf : Fixed g O f)
    (hr : Smooth O ρ) (hρ : Fixed g O ρ) (hδ : Fixed g O δ)
    (hs : ∀ i ≤ j, Reg O (W i)) (hw : ∀ i ≤ j, Fixed g O (W i)) :
    Fixed g O (forcing ρ δ f W j) := by
  intro x hx
  have hc : coeff δ (g x) = coeff δ x := by ext s; exact hδ x hx
  simp only [forcing,drift,Pi.sub_apply,Pi.add_apply,(hw j le_rfl).mixed ho hg hr hρ x hx,
    level ho hg (hf.lap ho) hs hw x hx,quadratic,Finset.sum_apply,Pi.mul_apply,
    (hw j le_rfl).rd 2 x hx,hc,show time (E N) (g x) = time (E N) x from rfl]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hw _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx,hw _ (Nat.sub_le ..) x hx]

end Corner.ShellInvariant
