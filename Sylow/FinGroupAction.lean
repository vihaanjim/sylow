import Sylow.FinGroup
import Mathlib.Data.Finset.Powerset

structure FinGroupAction (G: FinGroup α) (β : Type*) where
    finite : Fintype β
    map : α → β → β
    one_act : ∀ (x : β), map G.one x = x
    is_assoc : ∀ (a b : α), ∀ (x : β),
                         map (G.mul a b) x = map a (map b x)

namespace FinGroup
noncomputable def orbit (G : FinGroup α)(A : FinGroupAction G β) (x : β) : Finset β :=
    haveI : Fintype α := G.finite
    haveI : Fintype β := A.finite
    have : DecidableEq β := Classical.decEq β
    Finset.image (fun g => A.map g x) Finset.univ

noncomputable def all_orbits (G : FinGroup α)(A : FinGroupAction G β) : Finset (Finset β) :=
    haveI _ := A.finite
    haveI _ := G.finite
    haveI _ :  DecidableEq (Finset α) := Classical.decEq (Finset α)
    haveI _ :  DecidableEq (Finset β) := Classical.decEq (Finset β)
    Finset.image (fun x => G.orbit A x) Finset.univ

noncomputable def stab (G : FinGroup α)(A : FinGroupAction G β)(x : β) : SubGroup G :=
    haveI ha : Fintype α := G.finite
    have hb : DecidableEq β := Classical.decEq β
    {
        S := Finset.filter (fun g => A.map g x = x) Finset.univ
        subset := by
            intro g hg
            exact @Fintype.complete α G.finite g

        one_member := by
            rw [Finset.mem_filter]
            constructor
            exact Finset.mem_univ G.one
            rw [A.one_act]

        mul_closed := by
            intro a b h1 h2
            rw [Finset.mem_filter]
            constructor
            exact Finset.mem_univ (G.mul a b)
            rw [A.is_assoc]
            have a_stab := (Finset.mem_filter.mp h1).2
            have b_stab := (Finset.mem_filter.mp h2).2
            rw [b_stab]
            rw [a_stab]

        inv_closed := by
            intro a h
            rw [Finset.mem_filter]
            constructor
            exact Finset.mem_univ (G.inv a)
            have a_stab := (Finset.mem_filter.mp h).2
            have act_id : A.map (G.mul (G.inv a) a) x = x := by
                rw [G.inv_mul]
                rw [A.one_act]
            rw [A.is_assoc] at act_id
            rw [a_stab] at act_id
            exact act_id
    }

def left_mul (G : FinGroup α) : FinGroupAction G α :=
{
    finite := G.finite
    map := fun g x => G.mul g x
    one_act := by
        intro x
        apply G.one_mul
    is_assoc := by
        intro a b x
        apply G.mul_assoc
}

def left_mul_inj (G : FinGroup α)(g : α) : α ↪ α :=
{
    toFun := (G.left_mul.map g)
    inj' := by
        unfold Function.Injective
        unfold left_mul
        simp
        intro a1 a2 h
        -- h : G.mul g a1 = G.mul g a2
        -- |- a1 = a2
        calc
            a1 = G.mul G.one a1 := by rw [G.one_mul]
            _ = G.mul (G.mul (G.inv g) g) a1 := by rw [G.inv_mul]
            _ = G.mul (G.inv g) (G.mul g a1) := by rw [G.mul_assoc]
            _ = G.mul (G.inv g) (G.mul g a2) := by rw [h]
            _ = G.mul (G.mul (G.inv g) g) a2 := by rw [<- G.mul_assoc]
            _ = G.mul G.one a2 := by rw [<- G.inv_mul]
            _ = a2 := by rw [G.one_mul]
}


def conj (G : FinGroup α) : FinGroupAction G α :=
{
    finite := G.finite
    map := fun g x => G.mul (G.mul g x) (G.inv g)
    one_act := by
        intro x
        rw [FinGroup.inv_one]
        rw [G.one_mul]
        rw [G.mul_one]
    is_assoc := by
        intro a b x
        rw [FinGroup.inv_prod]
        simp [G.mul_assoc]
}

def coset (G : FinGroup α) : FinGroupAction G (Finset α) :=
{
    finite := by
        haveI ha : Fintype α := G.finite
        refine {elems := Finset.univ.powerset, complete := ?_}
        intro s
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_univ x
    map := fun g X => X.map (left_mul_inj G g)
    one_act := by
        intro X
        ext x
        simp [left_mul_inj, left_mul, G.one_mul]
    is_assoc := by
        intro a b X
        rewrite [X.map_map]
        simp [left_mul_inj]
        ext x
        simp [left_mul, G.mul_assoc]
}
end FinGroup
