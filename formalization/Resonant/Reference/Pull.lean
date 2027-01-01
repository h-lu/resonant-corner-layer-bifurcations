module
public import Resonant.NormalODE.Symbol

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace NormalODE
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O K : Set X} {P : Set Y}
    {x e : X} {F G : X → Line} {σ t s : ℝ} {m n : ℤ} {i j k : ℕ}

lemma sum_rates {ι : Type} {a : Finset ι} {f : ι → X → Line} (ho : IsOpen O)
    (h : ∀ i ∈ a, Reg O (f i) ∧ Rates O σ m (f i) k) :
    Reg O (∑ i ∈ a, f i) ∧ Rates O σ m (∑ i ∈ a, f i) k := by
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨(NormalODE.zero O σ m).reg,(NormalODE.zero O σ m).rates k⟩
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨hi',ht⟩ := h _ (Finset.mem_insert_self ..)
    obtain ⟨ha,hg⟩ := ih fun _ hx => h _ (Finset.mem_insert_of_mem hx)
    exact ⟨hi'.add ha,ht.add hg ho hi' ha⟩

variable {A : X → Y} {u : Y → Line}

lemma pull_reg (hf : Reg P u) (ha : ∀ x ∈ O, ContDiffAt ℝ ∞ A x)
    (hm : MapsTo A O P) : Reg O (u ∘ A) := by
  intro x hx s
  exact (hf _ (hm hx) s).comp (f := fun z : X × ℝ => (A z.1,z.2)) (x,s)
    (((ha _ hx).comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma pull_size (hf : NormalODE.Size P σ m u) (ha : ContinuousOn A O)
    (hm : MapsTo A O P) : NormalODE.Size O σ m (u ∘ A) := by
  intro K hk hc
  obtain ⟨C,hC,hb⟩ := hf _ (hm.mono_left hk).image_subset (hc.image_of_continuousOn (ha.mono hk))
  exact ⟨C,hC,hb.mono fun t ht x hx => ht _ (mem_image_of_mem _ hx)⟩

variable [FiniteDimensional ℝ Y]

lemma pull_order (hf : Order P σ m u) (ho : IsOpen O)
    (ha : ∀ x ∈ O, ContDiffAt ℝ ∞ A x) (hm : MapsTo A O P) :
    Order O σ m (u ∘ A) := by
  have hc : ContinuousOn A O := fun _ hx => (ha _ hx).continuousAt.continuousWithinAt
  refine ⟨pull_reg hf.reg ha hm,fun k => ?_⟩
  induction k generalizing u with
  | zero => exact pull_size hf.size hc hm
  | succ k ih =>
    refine ⟨pull_size hf.size hc hm,fun e => ?_⟩
    let b := Module.finBasis ℝ Y
    let c := fun i x => b.repr (fderiv ℝ A x e) i
    have hco (i) : Order O σ 0 (coeff (c i)) :=
      coefficient fun x hx => (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x
        (((ha x hx).fderiv_right (m := ∞) (by simp)).clm_apply (g := fun _ => e) contDiffAt_const)
    let B := fun i => coeff (c i) * (pd u (b i) ∘ A)
    have hb (i) : Reg O (B i) ∧ Rates O σ m (B i) k := by
      have h := pull_reg (hf.dir (b i)).reg ha hm
      refine ⟨(hco i).reg.mul h,?_⟩
      simpa only [zero_add] using ((hco i).rates k).mul
        (ih (hf.dir (b i))) ho (hco i).reg h
    refine (sum_rates (a := Finset.univ) ho (fun i _ => hb i)).2.congr ho ?_
    intro x hx
    ext s
    change fderiv ℝ ((fun y => u y s) ∘ A) x e = _
    rw [fderiv_comp _ ((hf.reg.at_s (hm hx) s).differentiableAt (by simp))
      ((ha _ hx).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
    conv_lhs => arg 2; rw [← b.sum_repr (fderiv ℝ A x e)]
    simp only [map_sum,map_smul,Finset.sum_apply]
    rfl

lemma pull_symbol (hf : Symbol P σ m u) (ho : IsOpen O)
    (ha : ∀ x ∈ O, ContDiffAt ℝ ∞ A x) (hm : MapsTo A O P) :
    Symbol O σ m (u ∘ A) :=
  fun j => pull_order (u := rd u j) (A := A) (hf j) ho ha hm

end Corner.RefBuild
