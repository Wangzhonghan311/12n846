module
public import Paper.Crossed
@[expose] public section
/-! Comparing the unlocalized bar complex with the computed Fox matrix.
The comparison uses both directions of the universal property. -/
set_option maxRecDepth 5500
namespace Paper
open Knot846
noncomputable section

variable {P : Exterior} {n : ℕ} (A : Base P n)
    (ρ : P.K →* L) (χ : Character n) {M : Type} [AddCommGroup M] [Module Loc M]

def values (A : Base P n) (d : P.K → M) (k : Idx n) := d (A.letter (column k))

theorem values_all (d : P.K → M) (hd : Crossed ρ P.z d) (a : Letter n) (ha : GoodLetter a) :
    assign (values A d) a = d (A.letter a) := by
  cases a with
  | meridianPower => exact (assign_z _).trans hd.1.symm
  | arc r j i =>
    change j < 5 at ha
    by_cases hi : i < 11
    · rw [assign_low _ _ _ _ ha hi]
      unfold values column
      dsimp only
      rw [show (11*j+i)/11 = j by omega,show (11*j+i)%11 = i by omega]
    · rw [assign_last _ _ _ _ (by omega),A.trivial_last r j i ha (by omega)]
      exact (Affine.derive d hd).symm

theorem to_rows (h : Matches A ρ χ) (d : P.K → M) (hd : Crossed ρ P.z d) :
    RowOK χ (values A d) := by
  apply (graph_rel A ρ χ h _).mp
  let f := Affine.sectionOf d hd
  have he (w : List (Letter n)) (hw : ∀ a ∈ w, GoodLetter a) :
      evalW (graph A ρ (values A d)) w = f (evalW A.letter w) := by
    unfold evalW
    rw [map_list_prod,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a ha
    exact Affine.ext rfl (values_all A ρ d hd a (hw a ha))
  intro r k
  rw [he _ (by unfold wordPair; apply side_good; omega),
    he _ (by unfold wordPair; apply side_good; omega),A.rel_lift r k]

theorem crossed_ext (d e : P.K → M) (hd : Crossed ρ P.z d) (he : Crossed ρ P.z e)
    (h : ∀ k, d (A.letter (column k)) = e (A.letter (column k))) : d = e := by
  have hv : values A d = values A e := funext h
  have hf : Affine.sectionOf d hd = Affine.sectionOf e he := by
    apply A.hom_ext
    · exact Affine.ext rfl (hd.1.trans he.1.symm)
    · intro r j i hj
      refine Affine.ext rfl ?_
      change d (A.letter (.arc r j i)) = e (A.letter (.arc r j i))
      rw [← values_all A ρ d hd (.arc r j i) hj,← values_all A ρ e he (.arc r j i) hj,hv]
  exact funext fun a => congrArg Affine.vec (DFunLike.congr_fun hf a)

def fromFox (h : Matches A ρ χ) : Universal ρ P.z (Coker (localFox χ)) := by
  have hcol := from_rows A ρ χ h (colClass (localFox χ)) (row_zero _)
  let d := hcol.choose
  have hd : Crossed ρ P.z d := hcol.choose_spec.1
  have hv : ∀ k, d (A.letter (column k)) = colClass (localFox χ) k := hcol.choose_spec.2
  refine ⟨d,hd,?_,?_⟩
  · intro V _ _ f hf
    obtain ⟨g,hg⟩ := cok_lift (localFox χ) (RingHom.id Loc) (values A f)
      (to_rows A ρ χ h f hf)
    have hu : Crossed ρ P.z (fun x => g (d x)) := by
      refine ⟨by simp [hd.1],?_⟩
      intro x y; simp [hd.2,map_smul]
    have hh := crossed_ext A ρ _ _ hu hf (by
      intro k
      rw [hv,hg]
      rfl)
    exact ⟨g,fun x => congrFun hh x⟩
  · intro V _ _ f g he
    apply cok_ext
    intro k
    rw [← hv]
    exact he _

variable {D : Data}

def pull (A : Base D.ext n) (η : D.fill.H →+ F) : Character n :=
  η.comp (A.coords D.fill).toAddMonoidHom

theorem twist_matches (B : Base D.ext n) (η : D.fill.H →+ F) :
    Matches B (twist D η) (pull B η) := by
  intro a ha
  cases a with
  | meridianPower => rw [Base.letter,twist_z,weight,φ_t]
  | arc r j i =>
    change j < 5 at ha
    rw [Base.letter,twist_s,← Polynomial.toLaurent_C,φ_poly,weight,pull,
      AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,B.coords_at D.fill r j i ha]
    rfl

/-- Unlocalized order from *any* square presentation of the group homology
of the cyclic kernel. Its determinant and the Fox determinant become associates. -/
theorem bar_to_fox (B : Base D.ext n) (η : D.fill.H →+ F)
    {C : Type} [AddCommGroup C] [Module L C] (b : Module.Basis D.ext.K L C)
    {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I I L)
    (e : Bar.H₁ b (twist D η) ≃ₗ[L] Coker T) :
    Associated (φ T.det) (toLoc (deletedFox (pull B η)).det) := by
  let u := fromBar T (z:=D.ext.z) e (by rw [twist_z]; exact φ_step)
  let w := fromFox B _ _ (twist_matches B η)
  have iso := u.equiv w
  rw [RingHom.map_det]
  exact order_formula _ ((fox_presentation _).trans iso.symm)
end
end Paper
