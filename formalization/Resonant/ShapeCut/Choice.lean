module
public import Resonant.ShapeCut.Log

@[expose] public noncomputable section
namespace Corner.ShapeCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}

lemma choose_width {D : ℕ → ℝ → Prop} (hd : ∀ j, ∀ᶠ a in 𝓝[>] (0:ℝ), D j a) :
    ∃ α, Down α ∧ StrictAnti α ∧ ∀ j, D j (α j) := by
  obtain ⟨b,_,hb,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hs (j : ℕ) (c : ℝ) (hc : 0 < c) :
      ∃ a ∈ Ioo (0:ℝ) c, a ≤ b j ∧ D j a := by
    have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 c ∧ a ≤ b j ∧ D j a :=
      Eventually.and (Ioo_mem_nhdsGT hc)
        (Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hb j))) (hd j))
    exact hh.exists
  choose! y hy using hs
  let α : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) (y 0 1) (fun j r => y (j+1) r) n
  have hp (j : ℕ) : 0 < α j ∧ α j ≤ b j ∧ D j (α j) := by
    induction j with
    | zero => exact ⟨(hy 0 1 one_pos).1.1,(hy 0 1 one_pos).2⟩
    | succ j ih => exact ⟨(hy _ _ ih.1).1.1,(hy _ _ ih.1).2⟩
  have ha : StrictAnti α := strictAnti_nat_of_succ_lt fun i => (hy (i+1) _ (hp i).1).1.2
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (hp i).1.le) (fun i => (hp i).2.1)
  exact ⟨α,⟨fun i => (hp i).1,ha.antitone,hh⟩,ha,fun i => (hp i).2.2⟩

lemma outside (ht : Cut θ 1) (ha : 0 < a) (hh : a < h) (j : ℕ) (ρ z x : ℝ) (F : Profile) :
    trace F θ j ρ h a =ᶠ[𝓝 (0,0,z,x)] 0 := by
  have hc : ContinuousAt (fun q : Box => h*Real.exp q.2.1) (0,0,z,x) := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds
    (show a < h*Real.exp ((0,0,z,x):Box).2.1 by simpa using hh))] with q hq
  change a < h*Real.exp q.2.1 at hq
  rw [trace,RefBuild.cut_off ht (((one_le_div ha).mpr hq.le).trans (le_abs_self _)),
    zero_mul,zero_mul,Pi.zero_apply]

def Small (K : Set ℝ) (θ : Line) (j : ℕ) (F : Profile) (a : ℝ) :=
  ∀ ρ ∈ K, ∀ h > (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x, ∀ k ≤ j+1,
    ‖iteratedFDeriv ℝ k (trace F θ j ρ h a) (0,0,z,x)‖ ≤
      (1/2:ℝ)^(j+1)*h^(half j)

lemma shrink (hg : Growing I (j+2:ℕ) F) (ho : IsOpen I) (hk : K ⊆ I)
    (hc : IsCompact K) (ht : Cut θ 1) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Small K θ j F a := by
  obtain ⟨C,hC,hb⟩ := bound hg ho hk hc ht
  obtain ⟨δ,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (restrict j hC)
  filter_upwards [Ioo_mem_nhdsGT hd] with a ha ρ hr h hp z hz x k hk'
  rcases le_or_gt h a with h'|h'
  · exact (hb _ hr _ _ _ _ hp h' k hk').trans (hh ⟨hp,h'.trans_lt ha.2⟩ z hz)
  rw [((outside ht ha.1 h' j ρ z x F).iteratedFDeriv ℝ k).eq_of_nhds]
  simp
  positivity

end Corner.ShapeCut
