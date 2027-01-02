module
public import Resonant.ShapeTail.Physical
public import Resonant.JetPull.Uniform

@[expose] public noncomputable section
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

lemma wide (H : Window R p) :
    ∀ᶠ i in R.l, |(p i).2.1| ≤ 8*Rlog (timeH (R.h i) (p i).1) := by
  filter_upwards [H.bound,H.zero.eventually (ge_mem_nhds one_pos),
    R.down.eventually (Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-4))),
    R.pos] with i hi ht hl hp
  apply hi.trans
  rw [Trial.width,Rlog,Rlog,timeH,one_div,one_div,Real.log_inv,Real.log_inv,
    Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  change (p i).1 ≤ 1 at ht
  have h₁ : -Real.log (R.h i) + 1 ≤ 2 * -(Real.log (R.h i) + (p i).1) := by linarith
  nlinarith [sq_le_sq₀ (by linarith : 0 ≤ -Real.log (R.h i)+1)
    (by linarith : 0 ≤ 2 * -(Real.log (R.h i) + (p i).1)) |>.mpr h₁]

lemma shift_eq (P : Revolution) (S : ℕ → ShapeODE.Profile) (θ : Line) (α : ℕ → ℝ)
    (ρ h t : ℝ) (n : ℕ) :
    (fun q => tail P S θ α ρ h n (q + (0,t,0,0))) =
    tail P S θ α ρ (timeH h t) n := by
  funext q
  have he : h*Real.exp (q.2.1+t) = timeH h t*Real.exp q.2.1 := by
    rw [add_comm,Real.exp_add,timeH,mul_assoc]
  simp only [tail,logBox,ShapeTail.finite,term,Prod.fst_add,Prod.snd_add,add_zero,he,
    show q.2.2 + (0,0) = q.2.2 from add_zero _]

lemma shifted (h₀ : Selection P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (hh : timeH h t ∈ Ioc (0:ℝ) 1)
    (hz : |z| ≤ 8*Rlog (timeH h t)) (x : ℝ) (n : ℕ) :
    ContDiffAt ℝ ∞ (tail P S θ α ρ h n) (0,t,z,x) ∧
    ∀ k ≤ n+1, ‖iteratedFDeriv ℝ k (tail P S θ α ρ h n) (0,t,z,x)‖ ≤ 1 := by
  obtain ⟨hg,hb⟩ := estimate h₀ hs hf hk hr hh hz x n
  rw [← shift_eq] at hg hb
  constructor
  · have ht : ((0,0,z,x):ShapeCut.Box) = (0,t,z,x) - (0,t,0,0) := by ext <;> simp
    rw [ht] at hg
    have he := hg.comp (f := fun q : ShapeCut.Box => q - (0,t,0,0)) (0,t,z,x)
      (contDiffAt_id.sub contDiffAt_const)
    simpa [Function.comp_def] using he
  intro k hkn
  have he := hb k hkn
  rw [iteratedFDeriv_comp_add_right] at he
  simp only [Prod.mk_add_mk,zero_add,add_zero] at he
  exact he.trans (Real.rpow_le_one hh.1.le hh.2 (by unfold ShapeCut.half; positivity))

end Corner.ShapeWindow
