module
public import Resonant.NormalODE.Intrinsic

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}
    {O K P : Set (E N × X)} {z : E N × X} {σ t : ℝ} {m : ℤ} {π : E N → E N}


section
variable {U : Set X}

lemma Order.fst (h : Order U σ m G) (ho : IsOpen U) :
    Order (U ×ˢ (univ : Set Y)) σ m (fun z => G z.1) := by
  have hp := ho.prod (isOpen_univ : IsOpen (univ : Set Y))
  have hs (B : X → Line) (hb : Order U σ m B) :
      Size (U ×ˢ (univ : Set Y)) σ m (fun z => B z.1) := by
    intro K hk hc
    obtain ⟨C,hC,he⟩ := hb.size (Prod.fst '' K) (image_subset_iff.mpr fun _ hz => (hk hz).1)
      (hc.image continuous_fst)
    exact ⟨C,hC,he.mono fun t ht z hz => ht _ (mem_image_of_mem _ hz)⟩
  refine ⟨fun z hz s => (h.reg _ hz.1 s).comp
    (f := fun p : (X × Y) × ℝ => (p.1.1,p.2)) (z,s)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd),fun k => ?_⟩
  induction k generalizing G with
  | zero => exact hs G h
  | succ k ih =>
    refine ⟨hs G h,fun e => (ih (h.dir e.1)).congr hp ?_⟩
    intro z hz
    ext s
    exact DFunLike.congr_fun ((((h.reg.at_s hz.1 s).differentiableAt (by simp)).hasFDerivAt.comp
      z (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt).fderiv) e

lemma Order.variable_dir [FiniteDimensional ℝ X] (h : Order U σ m G) (ho : IsOpen U)
    {v : X → X} (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) :
    Order U σ m (fun z => pd G (v z) z) := by
  let b := Module.finBasis ℝ X
  let a := fun i z => b.coord i (v z)
  have hs (i) : ∀ x ∈ U, ContDiffAt ℝ ∞ (a i) x :=
    fun x hx => (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contDiffAt.comp x (hv x hx)
  refine (Order.sum (s := Finset.univ) ho fun i _ =>
    (h.dir (b i)).by_coeff (hs i) ho).congr ho ?_
  intro z _
  ext t
  have ht := congrArg (fderiv ℝ (fun x => G x t) z) (b.sum_repr (v z))
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  simp only [Finset.sum_apply,Pi.mul_apply,coeff,pd]
  exact ht.symm

end

def slots (F : E N × X → Line) (j : ℕ) (w : Fin l → Y → X) (z : (E N × X) × Y) :=
  rd (pj F (fun b => w b z.2)) j z.1

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

lemma Order.add_slots (ho : IsOpen O) (hf : Reg O F) (h : Order O σ m (rd F j))
    {w : Fin l → Y → X} (hw : ∀ b, ContDiff ℝ ∞ (w b)) :
    Order (O ×ˢ (univ : Set Y)) σ m (slots F j w) := by
  have hp := ho.prod (isOpen_univ : IsOpen (univ : Set Y))
  induction l with
  | zero =>
    have he : slots F j w = fun z => rd F j z.1 := by ext; simp [slots,pj_zero]
    rw [he]
    exact h.fst ho
  | succ l ih =>
    let v : (E N × X) × Y → (E N × X) × Y := fun z => ((0,w 0 z.2),0)
    have hh := ih (w := Fin.tail w) (fun b => hw b.succ)
    refine (hh.variable_dir hp (v := v) (fun z _ =>
      (contDiffAt_const.prodMk ((hw 0).contDiffAt.comp (f := Prod.snd)
        z contDiffAt_snd)).prodMk contDiffAt_const)).congr hp ?_
    rintro ⟨⟨y,a⟩,u⟩ hz
    ext s
    let L := slots F j (Fin.tail w)
    let W := fun b => w b u
    have hd : DifferentiableAt ℝ (fun p => L p s) ((y,a),u) :=
      (hh.reg.at_s hz s).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun z => L (z,u) s) (y,a) :=
      hd.comp (f := fun z => (z,u)) (y,a) (differentiableAt_id.prodMk (differentiableAt_const _))
    symm
    refine (in_fst hd _).trans ((in_snd hd' _).trans ?_)
    have he := pj_rd_cons (Fin.tail W) (W 0)
      (j := j) ((hf _ hz.1 s).of_le (by generalize j+1+l = n; simp))
    rw [Fin.cons_self_tail] at he
    exact he


/-- The tensor entries evaluated with all parameter directions as
additional variables. -/
def box (d : Data N) (v : Fin i → E N) (F : E N × X → Line) (j l : ℕ)
    (p : (E N × X) × (Fin l → X)) :=
  block d v (rd (pj F p.2) j) p.1

lemma Order.box_bound (ho : IsOpen O) (hf : Reg O F) (h : Order O σ m (rd F j))
    (hn : ∀ z ∈ O, ContDiffAt ℝ ∞ d.normal z.1) (v : Fin i → E N) (l : ℕ) :
    Order (O ×ˢ univ) σ m (box d v F j l) := by
  have hp := ho.prod (isOpen_univ : IsOpen (univ : Set (Fin l → X)))
  induction i with
  | zero =>
    exact h.add_slots ho hf (w := fun i (w : Fin l → X) => w i) fun i =>
      contDiff_apply ℝ (fun _ => X) i
  | succ i ih =>
    let u := fun a : Fin i => v a.succ
    let D := fun (p : (E N × X) × (Fin l → X)) => ((project d p.1.1 (v 0), (0:X)),(0 : Fin l → X))
    have hd (p) (hz : p ∈ O ×ˢ (univ : Set (Fin l → X))) : ContDiffAt ℝ ∞ D p :=
      (((pr_smooth (hn _ hz.1) _).comp (f := fun z => z.1.1) p contDiffAt_fst.fst).prodMk
        contDiffAt_const).prodMk contDiffAt_const
    let B := fun (J : Fin i → Fin N) => box d (axes J) F j l
    let W := fun J (p : (E N × X) × (Fin l → X)) => wt d u J p.1.1
    have hw J (p) (hz : p ∈ O ×ˢ (univ : Set (Fin l → X))) : ContDiffAt ℝ ∞ (W J) p :=
      (wt_smooth (hn _ hz.1) u J).comp (f := fun z => z.1.1) p contDiffAt_fst.fst
    refine (Order.sum (s := Finset.univ) hp fun J _ =>
      ((ih (axes J)).variable_dir hp hd).by_coeff (hw J) hp).congr hp ?_
    rintro ⟨⟨y,a⟩,w⟩ hz
    ext s
    simp only [box,block,entry,frame_succ,Finset.sum_apply,Pi.mul_apply,coeff]
    refine Finset.sum_congr rfl fun J _ => congrArg (_ * ·) ?_
    have hb : DifferentiableAt ℝ (fun p => B J p s) ((y,a),w) :=
      ((ih (axes J)).reg.at_s hz s).differentiableAt (by simp)
    have hb' : DifferentiableAt ℝ (fun z => B J (z,w) s) (y,a) :=
      hb.comp (f := fun z => (z,w)) (y,a) (differentiableAt_id.prodMk (differentiableAt_const _))
    simp only [pd,D]
    exact ((in_fst hb _).trans (in_fst hb' _)).symm

end Corner.NormalODE
